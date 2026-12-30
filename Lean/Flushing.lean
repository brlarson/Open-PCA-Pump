import PO
import PCA
import StopButton
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# Flushing:  the flush button pumps flushing liquid until stop, and no infusion follows

Once infusion has ended, the needle is out and flushing liquid has replaced the drug, the clinician
presses the flush button (UC8.4), and the pump runs until the stop button is pressed (UC8.5).
Boss_Thread, on the buttons, sends `begin_flushing` and `end_flushing` to Rate_Controller:

- `flush_only_stopped`:  only a stopped pump, in `WaitForStart` or `PumpingSuspended`, starts to flush;
- `flush_ready`:  in either, the first instant that `begin_flushing` arrives, nothing else having been
  dispatched first, a transition to `Flushing` may be taken;
- `flush_commands_prime_rate`:  in every run that starts in `powerOn` with its assertion true, whenever
  one is taken, the infusion flow rate is sent, and the value sent is the prime rate, 600 ml per hour
  (1/6000000 m³/s);
- `flush_ends`:  in `Flushing`, when `end_flushing`, a hardware failure or Alarm_Thread's
  `stop_pumping_completely` arrives, nothing else having been dispatched first, a transition to
  `PumpingSuspended` may be taken;
- `flush_end_commands_zero`:  whenever one is taken, the value sent is 0;
- `never_infuses_after`:  once the pump has flushed, it only flushes or is suspended, for the rest of the
  run:  'start' does not infuse what is left of the flushing liquid.

That Boss_Thread sends `begin_flushing` and `end_flushing` is in `PowerOn.lean` (2026-12-29).

What this does not say:  that the reservoir holds flushing liquid and the needle is out, which nothing senses,
or how soon the pump stops.
-/

namespace Flushing
open PCA StopButton

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

variable {e : Env}

/-- Only a stopped pump starts to flush. -/
theorem flush_only_stopped (τ : Trans) (h : target τ = .Flushing) :
    source τ = .WaitForStart ∨ source τ = .PumpingSuspended := by
  cases τ <;> simp_all [source, target]

/-- The transition the flush button takes from a stopped state. -/
def flush : State → Trans
  | .PumpingSuspended => .flush_PumpingSuspended
  | _ => .flush_WaitForStart

/-- **The flush button is acted on.**  When the pump is stopped, in a state entered by `o`, and
`begin_flushing` arrives with nothing dispatched since, it may start to flush. -/
theorem flush_ready {s : State} (hs : s = .WaitForStart ∨ s = .PumpingSuspended) {o : Occurrence}
    {t : Time} (h : Arrives e e.begin_flushing t)
    (hq : ∀ u ∈ Set.Ico (birth o) t, ¬ Dispatches e o u s) :
    source (flush s) = s ∧ (machine e).condition (flush s) o t ∧ target (flush s) = .Flushing := by
  rcases hs with rfl | rfl <;> exact ⟨rfl, ⟨h, hq⟩, rfl⟩

/-- **What stops it:**  the stop button, a hardware failure, or an alarm that stops the pump. -/
theorem flush_ends {o : Occurrence} {t : Time}
    (hq : ∀ u ∈ Set.Ico (birth o) t, ¬ Dispatches e o u .Flushing) :
    (Arrives e e.end_flushing t →
      source .end_flush = .Flushing ∧ (machine e).condition .end_flush o t ∧
        target .end_flush = .PumpingSuspended) ∧
    (Arrives e e.hw_detected_failure t →
      source .alarm_halt_Flushing_hw_detected_failure = .Flushing ∧
        (machine e).condition .alarm_halt_Flushing_hw_detected_failure o t ∧
        target .alarm_halt_Flushing_hw_detected_failure = .PumpingSuspended) ∧
    (Arrives e e.stop_pumping_completely t →
      source .alarm_halt_Flushing_stop_pumping_completely = .Flushing ∧
        (machine e).condition .alarm_halt_Flushing_stop_pumping_completely o t ∧
        target .alarm_halt_Flushing_stop_pumping_completely = .PumpingSuspended) :=
  ⟨fun h => ⟨rfl, ⟨h, hq⟩, rfl⟩, fun h => ⟨rfl, ⟨h, hq⟩, rfl⟩, fun h => ⟨rfl, ⟨h, hq⟩, rfl⟩⟩

/-- The prime rate is 600 ml per hour. -/
theorem prime_of {t : Time} (h : «flush_WaitForStart.3/Q» e t) :
    realOf (GetIn e.infusion_flow_rate e.itm e.value t) = 1 / 6000000 := by
  have hA := e.assume t
  simp only [«flush_WaitForStart.3/Q», PO.dsl_and, PO.dsl_or, PO.dsl_eq] at h hA
  obtain ⟨hl, hr⟩ := h
  rw [hr]
  simp only [hl, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_self]
  casesm* _ ∧ _
  assumption

/-- A halted pump's rate is 0. -/
theorem zero_of {t : Time} (h : «end_flush.3/Q» e t) :
    realOf (GetIn e.infusion_flow_rate e.itm e.value t) = 0 := by
  simp only [«end_flush.3/Q», PO.dsl_and, PO.dsl_eq] at h
  rw [h.2, ite_eq_left h.1]

open PCA_2.Rate_Controller.i in
theorem «rate:flush_WaitForStart» {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.flush_WaitForStart) :
    ∃ snd : Occurrence, «sem:flush_WaitForStart.4» e snd ∧
      realOf (GetIn e.infusion_flow_rate e.itm e.value (birth snd)) = 1 / 6000000 := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.flush_WaitForStart (r.stateOcc i) t → («flush_WaitForStart.1/Q» e) t := fun t h => («flush_WaitForStart.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  have hP' := hc (hpre _ hP)
  obtain ⟨a1, a2, a3, a4, -, -, hst, hc1, hc2, hc3, -, -, -, hs1, hs2, hs3, hs4, -, -⟩ := hs
  have p1 := hst hP'
  have p2 := hc1 («tri:flush_WaitForStart.1» e a1 hs1 p1)
  have p3 := hc2 («tri:flush_WaitForStart.2» e a2 hs2 p2)
  have p4 := hc3 («tri:flush_WaitForStart.3» e a3 hs3 p3)
  exact ⟨a4, hs4, prime_of p4⟩

open PCA_2.Rate_Controller.i in
theorem «rate:flush_PumpingSuspended» {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.flush_PumpingSuspended) :
    ∃ snd : Occurrence, «sem:flush_PumpingSuspended.4» e snd ∧
      realOf (GetIn e.infusion_flow_rate e.itm e.value (birth snd)) = 1 / 6000000 := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.flush_PumpingSuspended (r.stateOcc i) t → («flush_WaitForStart.1/Q» e) t := fun t h => («flush_PumpingSuspended.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  have hP' := hc (hpre _ hP)
  obtain ⟨a1, a2, a3, a4, -, -, hst, hc1, hc2, hc3, -, -, -, hs1, hs2, hs3, hs4, -, -⟩ := hs
  have p1 := hst hP'
  have p2 := hc1 («tri:flush_PumpingSuspended.1» e a1 hs1 p1)
  have p3 := hc2 («tri:flush_PumpingSuspended.2» e a2 hs2 p2)
  have p4 := hc3 («tri:flush_PumpingSuspended.3» e a3 hs3 p3)
  exact ⟨a4, hs4, prime_of p4⟩

open PCA_2.Rate_Controller.i in
theorem «rate:end_flush» {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.end_flush) :
    ∃ snd : Occurrence, «sem:end_flush.4» e snd ∧
      realOf (GetIn e.infusion_flow_rate e.itm e.value (birth snd)) = 0 := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.end_flush (r.stateOcc i) t → («end_flush.1/Q» e) t := fun t h => («end_flush.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  have hP' := hc (hpre _ hP)
  obtain ⟨a1, a2, a3, a4, -, -, hst, hc1, hc2, hc3, -, -, -, hs1, hs2, hs3, hs4, -, -⟩ := hs
  have p1 := hst hP'
  have p2 := hc1 («tri:end_flush.1» e a1 hs1 p1)
  have p3 := hc2 («tri:end_flush.2» e a2 hs2 p2)
  have p4 := hc3 («tri:end_flush.3» e a3 hs3 p3)
  exact ⟨a4, hs4, zero_of p4⟩

open PCA_2.Rate_Controller.i in
theorem «rate:alarm_halt_Flushing_hw_detected_failure» {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_Flushing_hw_detected_failure) :
    ∃ snd : Occurrence, «sem:alarm_halt_Flushing_hw_detected_failure.4» e snd ∧
      realOf (GetIn e.infusion_flow_rate e.itm e.value (birth snd)) = 0 := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_Flushing_hw_detected_failure (r.stateOcc i) t → («alarm_halt_Flushing_hw_detected_failure.1/Q» e) t := fun t h => («alarm_halt_Flushing_hw_detected_failure.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  have hP' := hc (hpre _ hP)
  obtain ⟨a1, a2, a3, a4, -, -, hst, hc1, hc2, hc3, -, -, -, hs1, hs2, hs3, hs4, -, -⟩ := hs
  have p1 := hst hP'
  have p2 := hc1 («tri:alarm_halt_Flushing_hw_detected_failure.1» e a1 hs1 p1)
  have p3 := hc2 («tri:alarm_halt_Flushing_hw_detected_failure.2» e a2 hs2 p2)
  have p4 := hc3 («tri:alarm_halt_Flushing_hw_detected_failure.3» e a3 hs3 p3)
  exact ⟨a4, hs4, zero_of p4⟩

open PCA_2.Rate_Controller.i in
theorem «rate:alarm_halt_Flushing_stop_pumping_completely» {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.alarm_halt_Flushing_stop_pumping_completely) :
    ∃ snd : Occurrence, «sem:alarm_halt_Flushing_stop_pumping_completely.4» e snd ∧
      realOf (GetIn e.infusion_flow_rate e.itm e.value (birth snd)) = 0 := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.alarm_halt_Flushing_stop_pumping_completely (r.stateOcc i) t → («alarm_halt_Flushing_stop_pumping_completely.1/Q» e) t := fun t h => («alarm_halt_Flushing_stop_pumping_completely.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  have hP' := hc (hpre _ hP)
  obtain ⟨a1, a2, a3, a4, -, -, hst, hc1, hc2, hc3, -, -, -, hs1, hs2, hs3, hs4, -, -⟩ := hs
  have p1 := hst hP'
  have p2 := hc1 («tri:alarm_halt_Flushing_stop_pumping_completely.1» e a1 hs1 p1)
  have p3 := hc2 («tri:alarm_halt_Flushing_stop_pumping_completely.2» e a2 hs2 p2)
  have p4 := hc3 («tri:alarm_halt_Flushing_stop_pumping_completely.3» e a3 hs3 p3)
  exact ⟨a4, hs4, zero_of p4⟩

theorem starts_flush (τ : Trans) (h : target τ = .Flushing) :
    τ = .flush_WaitForStart ∨ τ = .flush_PumpingSuspended := by
  cases τ <;> simp_all [target]

theorem ends_flush (τ : Trans) (h : source τ = .Flushing) :
    τ = .end_flush ∨ τ = .alarm_halt_Flushing_hw_detected_failure ∨
      τ = .alarm_halt_Flushing_stop_pumping_completely := by
  cases τ <;> simp_all [source]

theorem flushed_stays (τ : Trans) (h : source τ = .Flushing ∨ source τ = .PumpingSuspended) :
    target τ = .Flushing ∨ target τ = .PumpingSuspended := by
  cases τ <;> simp_all [source, target]

/-- **Flushing is at the prime rate.** -/
theorem flush_commands_prime_rate {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (h : r.state (i + 1) = .Flushing) :
    ∃ snd : Occurrence, («sem:flush_WaitForStart.4» e snd ∨ «sem:flush_PumpingSuspended.4» e snd) ∧
      realOf (GetIn e.infusion_flow_rate e.itm e.value (birth snd)) = 1 / 6000000 := by
  rw [← r.target_step i hi] at h
  have hτ := starts_flush (r.step i) h
  rcases hτ with hτ | hτ
  · obtain ⟨a, hs, h⟩ := «rate:flush_WaitForStart» r hinit hi hτ; exact ⟨a, .inl hs, h⟩
  · obtain ⟨a, hs, h⟩ := «rate:flush_PumpingSuspended» r hinit hi hτ; exact ⟨a, .inr hs, h⟩

/-- **However it ends, the rate commanded is 0.** -/
theorem flush_end_commands_zero {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (h : r.state i = .Flushing) :
    ∃ snd : Occurrence,
      («sem:end_flush.4» e snd ∨ «sem:alarm_halt_Flushing_hw_detected_failure.4» e snd ∨
        «sem:alarm_halt_Flushing_stop_pumping_completely.4» e snd) ∧
      realOf (GetIn e.infusion_flow_rate e.itm e.value (birth snd)) = 0 := by
  rw [← r.source_step i hi] at h
  have hτ := ends_flush (r.step i) h
  rcases hτ with hτ | hτ | hτ
  · obtain ⟨a, hs, h⟩ := «rate:end_flush» r hinit hi hτ; exact ⟨a, .inl hs, h⟩
  · obtain ⟨a, hs, h⟩ := «rate:alarm_halt_Flushing_hw_detected_failure» r hinit hi hτ; exact ⟨a, .inr (.inl hs), h⟩
  · obtain ⟨a, hs, h⟩ := «rate:alarm_halt_Flushing_stop_pumping_completely» r hinit hi hτ; exact ⟨a, .inr (.inr hs), h⟩

/-- **No infusion follows a flush:**  once the pump has flushed, it only flushes or is suspended. -/
theorem never_infuses_after {n : ℕ} (r : Run (machine e) n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n)
    (h : r.state i = .Flushing) : r.state j = .Flushing ∨ r.state j = .PumpingSuspended := by
  induction j, hij using Nat.le_induction with
  | base => exact .inl h
  | succ k _ ih =>
    have hs := ih (Nat.le_of_succ_le hj)
    rw [← r.source_step k (Nat.lt_of_succ_le hj)] at hs
    rw [← r.target_step k (Nat.lt_of_succ_le hj)]
    exact flushed_stays (r.step k) hs

end Flushing
