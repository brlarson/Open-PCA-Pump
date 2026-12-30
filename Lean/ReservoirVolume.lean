import PO
import RVT
import SYS
open SFS PO
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# ReservoirVolume:  a low or an empty reservoir reaches Alarm_Thread and Boss_Thread

Reservoir_Volume_Tracker (`RVT.lean`, 2026-12-30) calculates what is left of the drug:  what the vial's
label says it holds, less the flow measured every 5 ms since it was loaded (`RVT.M_enough` and the
like).  While drug flows and less than 1 ml is left, it takes `is_low`, and sends `low_reservoir`;  with
less than 0.5 ml, `is_empty` or `low_is_empty`, and `empty_reservoir`.

- `told_in_time`:  it does not go on, in the period it finds too little left while drug flows, without
  telling of it.
- `low_reaches`, `empty_reaches`:  whenever it tells, what the ports there assume holds
  (`LOW_RESERVOIR`, `EMPTY_RESERVOIR`), and the event arrives at Alarm_Thread, which warns and slows the
  pump (`lr`) or alarms and stops it (`er`, `StopPump.lean`), and at Boss_Thread.

**Not here:**  that the volume calculated is what is in the reservoir.  The label may be wrong, the sensor
is off by up to 1 % of the flow, and a flow sampled every 5 ms is not its integral.
-/

namespace ReservoirVolume

variable {ev : RVT.Env} {eg : SYS.Operation_Thread_Group_i.Env} {es : SYS.PCA_Function_i.Env}
  {n : ℕ} {r : Run (RVT.machine ev) n}

/-- The ghosts the connections assert at their target ends are the tracker's. -/
structure Wiring (ev : RVT.Env) (eg : SYS.Operation_Thread_Group_i.Env)
    (es : SYS.PCA_Function_i.Env) : Prop where
  group : eg.iPCA_Assertions = ev.iPCA_Assertions
  groupLow : eg.LOW_RESERVOIR = ev.LOW_RESERVOIR
  groupEmpty : eg.EMPTY_RESERVOIR = ev.EMPTY_RESERVOIR
  function : es.iPCA_Assertions = ev.iPCA_Assertions
  functionLow : es.LOW_RESERVOIR = ev.LOW_RESERVOIR
  functionEmpty : es.EMPTY_RESERVOIR = ev.EMPTY_RESERVOIR

/-- From a port of the tracker to Alarm_Thread's:  three delegations out (the thread group's, the
process's and the operation subsystem's), `PCA_Function.i`'s `o_s`, and two in (the safety
subsystem's and the alarm process's). -/
structure Path (src alarm : Occurrence) where
  group : Occurrence
  process : Occurrence
  operation : Occurrence
  safety : Occurrence
  alarmProcess : Occurrence
  out₁ : EventConnectionOutSemantics src group
  out₂ : EventConnectionOutSemantics group process
  out₃ : EventConnectionOutSemantics process operation
  o_s : EventConnectionSemantics operation safety
  in₁ : EventConnectionInSemantics safety alarmProcess
  in₂ : EventConnectionInSemantics alarmProcess alarm

/-- An event sent at `t` arrives, no earlier. -/
theorem Path.delivers {src alarm : Occurrence} (p : Path src alarm) {t : Time} (h : Occurs src t) :
    ∃ u : Time, t ≤ u ∧ Arrives alarm u :=
  let ⟨u, h1, h2⟩ := p.o_s t (p.out₃ t (p.out₂ t (p.out₁ t h)))
  ⟨u, h1, p.in₂ u (p.in₁ u h2)⟩

/-- **It tells in time.**  When a period's flow has been taken off, the tracker goes on without telling
that the reservoir is low only if no more than the sensor's tolerance flows or 1 ml is left;  and, low,
without telling that it is empty, only if no more than that flows or 0.5 ml is left. -/
theorem told_in_time {i : ℕ} (hi : i < n) :
    (r.step i = RVT.Trans.enough_left → RVT.X_enough_left ev (birth (r.perf i))) ∧
      (r.step i = RVT.Trans.still_low → RVT.X_still_low ev (birth (r.perf i))) := by
  constructor <;> intro h <;> (have ht := r.taken i hi; rw [h] at ht; exact ht)

/-- A run from power on. -/
def FromPowerOn (r : Run (RVT.machine ev) n) : Prop :=
  0 < n → r.state 0 = RVT.State.powerOn ∧ RVT.assertion ev .powerOn (birth (r.perf 0))

/-- **A low reservoir reaches Alarm_Thread and Boss_Thread.** -/
theorem low_reaches (w : Wiring ev eg es) {alarm boss : Occurrence}
    (p : Path ev.low_reservoir alarm) (b : EventConnectionSemantics ev.low_reservoir boss)
    (h0 : FromPowerOn r) {i : ℕ} (hi : i < n) (h : r.step i = RVT.Trans.is_low) :
    ∃ snd : Occurrence,
      (SYS.PCA_Function_i.target es .o_s_16 () (birth snd) ∧
        ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives alarm u) ∧
      (SYS.Operation_Thread_Group_i.target eg .blr () (birth snd) ∧
        ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives boss u) := by
  obtain ⟨snd, ho, hM⟩ := RVT.«sends:is_low.1» ev r h0 hi h
  refine ⟨snd, ⟨?_, p.delivers ho⟩, ⟨?_, b _ ho⟩⟩
  · simp only [SYS.PCA_Function_i.target, w.function, w.functionLow]; exact hM
  · simp only [SYS.Operation_Thread_Group_i.target, w.group, w.groupLow]; exact hM

/-- **An empty reservoir reaches Alarm_Thread and Boss_Thread**, found with enough left a period before
(`is_empty`, a bolus or priming) or already low (`low_is_empty`). -/
theorem empty_reaches (w : Wiring ev eg es) {alarm boss : Occurrence}
    (p : Path ev.empty_reservoir alarm) (b : EventConnectionSemantics ev.empty_reservoir boss)
    (h0 : FromPowerOn r) {i : ℕ} (hi : i < n)
    (h : r.step i = RVT.Trans.is_empty ∨ r.step i = RVT.Trans.low_is_empty) :
    ∃ snd : Occurrence,
      (SYS.PCA_Function_i.target es .o_s_17 () (birth snd) ∧
        ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives alarm u) ∧
      (SYS.Operation_Thread_Group_i.target eg .ber () (birth snd) ∧
        ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives boss u) := by
  obtain ⟨snd, ho, hM⟩ : ∃ snd : Occurrence, Occurs ev.empty_reservoir (effectiveEnd snd) ∧
      RVT.«is_empty.1/Q» ev (birth snd) := by
    rcases h with h | h
    · exact RVT.«sends:is_empty.1» ev r h0 hi h
    · exact RVT.«sends:low_is_empty.1» ev r h0 hi h
  refine ⟨snd, ⟨?_, p.delivers ho⟩, ⟨?_, b _ ho⟩⟩
  · simp only [SYS.PCA_Function_i.target, w.function, w.functionEmpty]; exact hM
  · simp only [SYS.Operation_Thread_Group_i.target, w.group, w.groupEmpty]; exact hM

end ReservoirVolume
