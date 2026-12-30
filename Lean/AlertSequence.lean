import PO
import ASW
import SYS
open SFS PO
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# AlertSequence:  the third alert-stop-start sequence reaches Alarm_Thread

An alert, a press of the stop button and a press of the start button are a sequence.  When a third is
completed within 10 minutes of the first, the pump is to stop (R5.5.0(18), EC23).
Alert_Sequence_Watcher (`ASW.lean`) finds it, on `third` or `third_alerted`, and sends
`alert_stop_start`.  This file chains that send through `PCA_Alarm_Process.i`'s connection `sqs` to
Alarm_Thread, whose transition `ass` stops the pump (`StopPump.lean`).

`FIRST_OF_THREE` is when the last-but-two sequence ended, on the watcher's assumption that its variable
`one_before` keeps it (`ASW.Env.assume`).
-/

namespace AlertSequence

/-- The ghost and property `sqs` asserts at its target end are the watcher's. -/
structure Wiring (ew : ASW.Env) (ea : SYS.PCA_Alarm_Process_i.Env) : Prop where
  iPCA_Assertions : ea.iPCA_Assertions = ew.iPCA_Assertions
  FIRST_OF_THREE : ea.FIRST_OF_THREE = ew.FIRST_OF_THREE
  iPCA_Properties : ea.iPCA_Properties = ew.iPCA_Properties
  Alert_Sequence_Period_s : ea.Alert_Sequence_Period_s = ew.Alert_Sequence_Period_s

variable {ew : ASW.Env} {ea : SYS.PCA_Alarm_Process_i.Env}

/-- **The third sequence reaches Alarm_Thread.**  In every run of Alert_Sequence_Watcher that starts
in `powerOn` with its assertion true, whenever it takes `third` or `third_alerted`, the first of the
last three sequences was within the period when it sends, as Alarm_Thread's port assumes, and the
event arrives there. -/
theorem third_reaches (w : Wiring ew ea) {p : Occurrence}
    (c : EventConnectionSemantics ew.alert_stop_start p) {n : ℕ} (r : Run (ASW.machine ew) n)
    (hinit : 0 < n → r.state 0 = ASW.State.powerOn ∧ ASW.assertion ew .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = ASW.Trans.third ∨ r.step i = ASW.Trans.third_alerted) :
    ∃ snd : Occurrence, SYS.PCA_Alarm_Process_i.target ea .sqs () (birth snd) ∧
      ∃ u : Time, effectiveEnd snd ≤ u ∧ Arrives p u := by
  obtain ⟨snd, ho, hM⟩ : ∃ snd : Occurrence, Occurs ew.alert_stop_start (effectiveEnd snd) ∧
      ASW.«third.1/Q» ew (birth snd) := by
    rcases hτ with h | h
    · exact ASW.«sends:third.1» ew r hinit hi h
    · exact ASW.«sends:third_alerted.1» ew r hinit hi h
  refine ⟨snd, ?_, c _ ho⟩
  simp only [SYS.PCA_Alarm_Process_i.target, w.iPCA_Assertions, w.FIRST_OF_THREE, w.iPCA_Properties,
    w.Alert_Sequence_Period_s]
  exact hM

end AlertSequence
