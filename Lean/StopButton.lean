import PO
import PCA
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# StopButton:  the stop button stops infusion

Requirement R5.5.0(6):  upon the clinician's pressing of the stop button, stop infusion.  Boss_Thread
handles the button:  while infusing it sends `halt_infusion`, which arrives at Rate_Controller.  Until
2026-12-28 no transition of Rate_Controller read it.  Now, in every run of Rate_Controller that starts
in `powerOn` with its assertion true:

- `stop_ready`:  in each of the six states that infuse (`infusing`), the first instant that
  `halt_infusion` arrives, nothing else having been dispatched first, `stop s` may be taken;
- `stop_commands_zero`:  whenever it is taken, the infusion flow rate is sent, and the value sent
  is 0 (`«zero:stop_PumpBasalRate»`, ...:  by the send in its effect);
- `stop_then`:  it leaves the pump in `WaitForStart`, where 'start' resumes infusion at the basal
  rate, or from `PumpKVORate`, an alarm's, in `PumpingSuspended`, both of which assert `HALT()`;
- `suspended_only_flushes`:  only flushing (UC8, 2026-12-29;  Flushing.lean) leaves `PumpingSuspended`:
  after a stop at the KVO rate, or an alarm while stopped, 'start' does not resume.

That Boss_Thread sends `halt_infusion` is in `PowerOn.lean` (2026-12-29).

What this does not say:  how soon the pump then stops, or that a run takes `stop s`.
-/

namespace StopButton
open PCA

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- The states that infuse. -/
inductive infusing : State → Prop
  | basal : infusing .PumpBasalRate
  | patient : infusing .PumpPatientButtonVTBI
  | clinician : infusing .PumpCCBRate
  | both : infusing .ButtonDuringSquare
  | kvo : infusing .PumpKVORate
  | network : infusing .PumpNetworkKVORate

/-- The transition the stop button takes from a state that infuses. -/
def stop : State → Trans
  | .PumpPatientButtonVTBI => .stop_PumpPatientButtonVTBI
  | .PumpCCBRate => .stop_PumpCCBRate
  | .ButtonDuringSquare => .stop_ButtonDuringSquare
  | .PumpKVORate => .stop_PumpKVORate
  | .PumpNetworkKVORate => .stop_PumpNetworkKVORate
  | _ => .stop_PumpBasalRate

/-- An event arrives at port `p`. -/
def Arrives (e : Env) (p : Occurrence) (t : Time) : Prop :=
  interpAt (Assert.DSLCond.toCond p) t ∧
    ∃ v : Item, Assert.DSLMem.mem v (GetIn p e.incomingBuffer e.elements t)

/-- What is dispatched in each state that primes, waits for 'start' or flush, infuses or flushes:  priming's or a
bolus's end, a request, a clinician's choice of duration, an alarm's or warning's event, the network's
KVO rate, the stop button, or 'start'.  `o` is the state's occurrence:  a clinician's bolus ends when
what remains of it has elapsed since the state was entered. -/
def Dispatches (e : Env) (o : Occurrence) (t : Time) : State → Prop
  | .Priming => Arrives e e.end_priming t ∨ TimedOut {e.begin_priming} 6.0 t ∨
      Arrives e e.hw_detected_failure t ∨ Arrives e e.stop_pumping_completely t ∨
      Arrives e e.pump_at_KVO_rate t
  | .WaitForStart => Arrives e e.begin_priming t ∨ Arrives e e.begin_infusion t ∨
      Arrives e e.hw_detected_failure t ∨ Arrives e e.stop_pumping_completely t ∨
      Arrives e e.pump_at_KVO_rate t ∨ Arrives e e.begin_flushing t
  | .PumpingSuspended => Arrives e e.begin_flushing t
  | .Flushing => Arrives e e.end_flushing t ∨ Arrives e e.hw_detected_failure t ∨
      Arrives e e.stop_pumping_completely t
  | .PumpBasalRate => Arrives e e.patient_request_not_too_soon t ∨ Arrives e e.cp_bolus_duration t ∨
      Arrives e e.cp_clinician_request_bolus t ∨ Arrives e e.hw_detected_failure t ∨
      Arrives e e.stop_pumping_completely t ∨ Arrives e e.pump_at_KVO_rate t ∨
      Arrives e e.halt_infusion t ∨ Arrives e e.network_KVO_rate t
  | .PumpPatientButtonVTBI | .ButtonDuringSquare =>
      TimedOut {e.patient_request_not_too_soon} (realOf (Get e.Rate_Controller e.pb_duration t)) t ∨
      Arrives e e.hw_detected_failure t ∨ Arrives e e.stop_pumping_completely t ∨
      Arrives e e.pump_at_KVO_rate t ∨ Arrives e e.halt_infusion t ∨
      Arrives e e.network_KVO_rate t
  | .PumpCCBRate =>
      ElapsedSince o (realOf (Get e.Rate_Controller e.square_remaining t)) t ∨
      Arrives e e.patient_request_not_too_soon t ∨ Arrives e e.hw_detected_failure t ∨
      Arrives e e.stop_pumping_completely t ∨ Arrives e e.pump_at_KVO_rate t ∨
      Arrives e e.halt_infusion t ∨ Arrives e e.network_KVO_rate t
  | .PumpKVORate => Arrives e e.halt_infusion t ∨ Arrives e e.hw_detected_failure t ∨
      Arrives e e.stop_pumping_completely t
  | .PumpNetworkKVORate => Arrives e e.begin_infusion t ∨ Arrives e e.pump_at_KVO_rate t ∨
      Arrives e e.hw_detected_failure t ∨ Arrives e e.stop_pumping_completely t ∨
      Arrives e e.halt_infusion t
  | _ => False

variable {e : Env}

/-- A halted pump's rate is 0. -/
theorem zero_of_halt {t : Time} (h : «prd_end_priming.3/Q» e t) :
    realOf (GetIn e.infusion_flow_rate e.itm e.value t) = 0 := by
  simp only [«prd_end_priming.3/Q», PO.dsl_and, PO.dsl_eq] at h
  rw [h.2.2, ite_eq_left h.1]


open PCA_2.Rate_Controller.i in
theorem «zero:stop_PumpBasalRate» {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_PumpBasalRate) :
    ∃ snd : Occurrence, «sem:stop_PumpBasalRate.4» e snd ∧
      realOf (GetIn e.infusion_flow_rate e.itm e.value (birth snd)) = 0 := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_PumpBasalRate (r.stateOcc i) t → («stop_PumpBasalRate.1/Q» e) t := fun t h => («stop_PumpBasalRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  have hP' := hc (hpre _ hP)
  obtain ⟨a1, a2, a3, a4, -, -, hst, hc1, hc2, hc3, -, -, -, hs1, hs2, hs3, hs4, -, -⟩ := hs
  have p1 := hst ((fun _ h => h) _ hP')
  have p2 := hc1 («tri:stop_PumpBasalRate.1» e a1 hs1 p1)
  have p3 := hc2 («tri:stop_PumpBasalRate.2» e a2 hs2 p2)
  have p4 := hc3 («tri:stop_PumpBasalRate.3» e a3 hs3 p3)
  exact ⟨a4, hs4, zero_of_halt p4⟩


open PCA_2.Rate_Controller.i in
theorem «zero:stop_PumpPatientButtonVTBI» {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_PumpPatientButtonVTBI) :
    ∃ snd : Occurrence, «sem:stop_PumpPatientButtonVTBI.4» e snd ∧
      realOf (GetIn e.infusion_flow_rate e.itm e.value (birth snd)) = 0 := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_PumpPatientButtonVTBI (r.stateOcc i) t → («stop_PumpPatientButtonVTBI.1/Q» e) t := fun t h => («stop_PumpPatientButtonVTBI.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  have hP' := hc (hpre _ hP)
  obtain ⟨a1, a2, a3, a4, -, -, hst, hc1, hc2, hc3, -, -, -, hs1, hs2, hs3, hs4, -, -⟩ := hs
  have p1 := hst ((fun _ h => h) _ hP')
  have p2 := hc1 («tri:stop_PumpPatientButtonVTBI.1» e a1 hs1 p1)
  have p3 := hc2 («tri:stop_PumpPatientButtonVTBI.2» e a2 hs2 p2)
  have p4 := hc3 («tri:stop_PumpPatientButtonVTBI.3» e a3 hs3 p3)
  exact ⟨a4, hs4, zero_of_halt p4⟩


open PCA_2.Rate_Controller.i in
theorem «zero:stop_PumpCCBRate» {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_PumpCCBRate) :
    ∃ snd : Occurrence, «sem:stop_PumpCCBRate.4» e snd ∧
      realOf (GetIn e.infusion_flow_rate e.itm e.value (birth snd)) = 0 := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_PumpCCBRate (r.stateOcc i) t → («stop_PumpCCBRate.1/Q» e) t := fun t h => («stop_PumpCCBRate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  have hP' := hc (hpre _ hP)
  obtain ⟨a1, a2, a3, a4, -, -, hst, hc1, hc2, hc3, -, -, -, hs1, hs2, hs3, hs4, -, -⟩ := hs
  have p1 := hst ((fun _ h => h) _ hP')
  have p2 := hc1 («tri:stop_PumpCCBRate.1» e a1 hs1 p1)
  have p3 := hc2 («tri:stop_PumpCCBRate.2» e a2 hs2 p2)
  have p4 := hc3 («tri:stop_PumpCCBRate.3» e a3 hs3 p3)
  exact ⟨a4, hs4, zero_of_halt p4⟩


open PCA_2.Rate_Controller.i in
theorem «zero:stop_ButtonDuringSquare» {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_ButtonDuringSquare) :
    ∃ snd : Occurrence, «sem:stop_ButtonDuringSquare.4» e snd ∧
      realOf (GetIn e.infusion_flow_rate e.itm e.value (birth snd)) = 0 := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_ButtonDuringSquare (r.stateOcc i) t → («stop_PumpPatientButtonVTBI.1/Q» e) t := fun t h => («stop_ButtonDuringSquare.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  have hP' := hc (hpre _ hP)
  obtain ⟨a1, a2, a3, a4, -, -, hst, hc1, hc2, hc3, -, -, -, hs1, hs2, hs3, hs4, -, -⟩ := hs
  have p1 := hst ((fun _ h => h) _ hP')
  have p2 := hc1 («tri:stop_ButtonDuringSquare.1» e a1 hs1 p1)
  have p3 := hc2 («tri:stop_ButtonDuringSquare.2» e a2 hs2 p2)
  have p4 := hc3 («tri:stop_ButtonDuringSquare.3» e a3 hs3 p3)
  exact ⟨a4, hs4, zero_of_halt p4⟩


open PCA_2.Rate_Controller.i in
theorem «zero:stop_PumpKVORate» {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_PumpKVORate) :
    ∃ snd : Occurrence, «sem:stop_PumpKVORate.4» e snd ∧
      realOf (GetIn e.infusion_flow_rate e.itm e.value (birth snd)) = 0 := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_PumpKVORate (r.stateOcc i) t → («stop_PumpKVORate.1/Q» e) t := fun t h => («stop_PumpKVORate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  have hP' := hc (hpre _ hP)
  obtain ⟨a1, a2, a3, a4, -, -, hst, hc1, hc2, hc3, -, -, -, hs1, hs2, hs3, hs4, -, -⟩ := hs
  have p1 := hst ((fun _ h => h) _ hP')
  have p2 := hc1 («tri:stop_PumpKVORate.1» e a1 hs1 p1)
  have p3 := hc2 («tri:stop_PumpKVORate.2» e a2 hs2 p2)
  have p4 := hc3 («tri:stop_PumpKVORate.3» e a3 hs3 p3)
  exact ⟨a4, hs4, zero_of_halt p4⟩

open PCA_2.Rate_Controller.i in
theorem «zero:stop_PumpNetworkKVORate» {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_PumpNetworkKVORate) :
    ∃ snd : Occurrence, «sem:stop_PumpNetworkKVORate.4» e snd ∧
      realOf (GetIn e.infusion_flow_rate e.itm e.value (birth snd)) = 0 := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PCA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_PumpNetworkKVORate (r.stateOcc i) t → («stop_PumpKVORate.1/Q» e) t := fun t h => («stop_PumpNetworkKVORate.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  have hP' := hc (hpre _ hP)
  obtain ⟨a1, a2, a3, a4, -, -, hst, hc1, hc2, hc3, -, -, -, hs1, hs2, hs3, hs4, -, -⟩ := hs
  have p1 := hst ((fun _ h => h) _ hP')
  have p2 := hc1 («tri:stop_PumpNetworkKVORate.1» e a1 hs1 p1)
  have p3 := hc2 («tri:stop_PumpNetworkKVORate.2» e a2 hs2 p2)
  have p4 := hc3 («tri:stop_PumpNetworkKVORate.3» e a3 hs3 p3)
  exact ⟨a4, hs4, zero_of_halt p4⟩

/-- **The stop button is acted on.**  In a state that infuses, entered by `o`, when `halt_infusion`
arrives with nothing dispatched since, the transition it takes may be taken. -/
theorem stop_ready {s : State} (hs : infusing s) {o : Occurrence} {t : Time}
    (h : Arrives e e.halt_infusion t) (hq : ∀ u ∈ Set.Ico (birth o) t, ¬ Dispatches e o u s) :
    source (stop s) = s ∧ (machine e).condition (stop s) o t := by
  cases hs <;> exact ⟨rfl, h, hq⟩

/-- **The stop button stops infusion.**  Whenever it is taken, the infusion flow rate is sent, and
the value sent is 0. -/
theorem stop_commands_zero {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) {s : State} (hs : infusing s) (hτ : r.step i = stop s) :
    ∃ snd : Occurrence, realOf (GetIn e.infusion_flow_rate e.itm e.value (birth snd)) = 0 := by
  cases hs
  · obtain ⟨a, -, h⟩ := «zero:stop_PumpBasalRate» r hinit hi hτ; exact ⟨a, h⟩
  · obtain ⟨a, -, h⟩ := «zero:stop_PumpPatientButtonVTBI» r hinit hi hτ; exact ⟨a, h⟩
  · obtain ⟨a, -, h⟩ := «zero:stop_PumpCCBRate» r hinit hi hτ; exact ⟨a, h⟩
  · obtain ⟨a, -, h⟩ := «zero:stop_ButtonDuringSquare» r hinit hi hτ; exact ⟨a, h⟩
  · obtain ⟨a, -, h⟩ := «zero:stop_PumpKVORate» r hinit hi hτ; exact ⟨a, h⟩
  · obtain ⟨a, -, h⟩ := «zero:stop_PumpNetworkKVORate» r hinit hi hτ; exact ⟨a, h⟩

/-- **After it**, the pump waits for 'start', or, stopped at the KVO rate, is suspended. -/
theorem stop_then {n : ℕ} (r : Run (machine e) n) {i : ℕ} (hi : i < n) {s : State}
    (hs : infusing s) (hτ : r.step i = stop s) :
    r.state (i + 1) = if s = State.PumpKVORate then State.PumpingSuspended else State.WaitForStart := by
  rw [← r.target_step i hi, hτ]
  cases hs <;> simp [stop, machine, target]

/-- An alarm that stops the pump, while it is stopped, suspends it. -/
theorem alarm_while_stopped :
    target .alarm_halt_WaitForStart_hw_detected_failure = .PumpingSuspended ∧
      target .alarm_halt_WaitForStart_stop_pumping_completely = .PumpingSuspended ∧
      source .alarm_halt_WaitForStart_hw_detected_failure = .WaitForStart ∧
      source .alarm_halt_WaitForStart_stop_pumping_completely = .WaitForStart :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Only flushing leaves a suspended pump:  stop, then start, does not get round an alarm that stopped it. -/
theorem suspended_only_flushes (τ : Trans) (h : source τ = State.PumpingSuspended) :
    τ = .flush_PumpingSuspended ∧ target τ = .Flushing := by
  cases τ <;> simp_all [source, target]

end StopButton
