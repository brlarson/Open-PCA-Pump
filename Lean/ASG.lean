import PO
import ASG_2
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-!
# ASG:  Alarm_Signal_Thread.i is correct

Written by the SFS Proof Assistant's `Correct.py` from `ASG_0.po` .. `ASG_2.po`, its obligations
proved in `ASG_2.lean`:  regenerate it, rather than edit it, when they change.

- `machine`:  Alarm_Signal_Thread.i's state machine as `PO.Machine` sees it:  7 states, 3 of them complete,
  and 19 transitions;
- `vc_transition`:  each transition's VC from its obligations, each rule of its reduction one of
  `PO`'s or `SFS`'s soundness lemmas, the semantics of each action of its effect what the
  transition's performance does (`performs`);  what its precondition gives is taken at the
  dispatch, where its `NoneSince` holds, and only that is carried into the effect;
- `vcs`:  with each complete state's invariant VC and each Serban's theorem;
- `ASG_correct`:  every run of it that starts in `powerOn` is correct (`PO.machine_correct`).

Each condition is the term `cond%` elaborates its formula to, read back from Lean, so that
`po_apply` unifies it with the obligations' theorems.
-/

namespace ASG

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Alarm_Signal_Thread.i's features, as its obligations bind them, and its assumptions (VCgen's, every
obligation's `A`), which hold at every instant. -/
structure Env where
  by_network : KerML.Root.Element
  Alarm_Signal_Thread : Occurrence
  choice : KerML.Root.Element
  cp_inactivation : Occurrence
  network_inactivation : Occurrence
  incomingBuffer : KerML.Root.Element
  elements : KerML.Root.Element
  network_lost : Occurrence
  stop_button_pressed : Occurrence
  alarm_signals : Occurrence
  itm : KerML.Root.Element
  value : KerML.Root.Element
  assume : ∀ condNow : Time,
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get Alarm_Signal_Thread by_network condNow) trueItem)
    (Assert.DSLEq.eq (Get Alarm_Signal_Thread by_network condNow) falseItem)

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `M_sounding`:  << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >> -/
def M_sounding (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice condNow) (enumItem "AlarmInactivation" "On")

/-- `M_paused`:  << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >> -/
def M_paused (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice condNow) (enumItem
    "AlarmInactivation" "Alarm_Paused")) (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice
    condNow) (enumItem "AlarmInactivation" "Audio_Paused"))

/-- `M_silenced`:  << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >> -/
def M_silenced (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice condNow) (enumItem
    "AlarmInactivation" "On"))

/-- `turn_on`s guard. -/
def X_turn_on (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice condNow) (enumItem "AlarmInactivation" "On")

/-- `pause`s guard. -/
def X_pause (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice condNow) (enumItem
    "AlarmInactivation" "Alarm_Paused")) (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice
    condNow) (enumItem "AlarmInactivation" "Audio_Paused"))

/-- `turn_off`s guard. -/
def X_turn_off (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLEq.eq (Get
    e.Alarm_Signal_Thread e.choice condNow) (enumItem "AlarmInactivation" "On"))) (Assert.DSLNot.neg
    (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice condNow) (enumItem "AlarmInactivation"
    "Alarm_Paused")))) (Assert.DSLNot.neg (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice
    condNow) (enumItem "AlarmInactivation" "Audio_Paused")))

/-- `reactivate_paused`s guard. -/
def X_reactivate_paused (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.by_network condNow) trueItem

/-- `keep_paused`s guard. -/
def X_keep_paused (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.by_network condNow) trueItem)

/-- `reactivate_silenced`s guard. -/
def X_reactivate_silenced (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.by_network condNow) trueItem

/-- `keep_silenced`s guard. -/
def X_keep_silenced (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.by_network condNow) trueItem)

/-- `cp_sounding`'s condition (its source's occurrence `o`). -/
def X_cp_sounding (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_inactivation)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.cp_inactivation e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_inactivation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_inactivation e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_inactivation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_inactivation e.incomingBuffer e.elements u)))))

/-- `net_sounding`'s condition (its source's occurrence `o`). -/
def X_net_sounding (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_inactivation)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.network_inactivation e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_inactivation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_inactivation e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_inactivation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_inactivation e.incomingBuffer e.elements u)))))

/-- `cp_paused`'s condition (its source's occurrence `o`). -/
def X_cp_paused (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_inactivation)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.cp_inactivation e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_inactivation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_inactivation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_inactivation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_inactivation e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (TimedOut {e.alarm_signals} (600.0 : ℝ) u) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_lost) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_lost e.incomingBuffer e.elements u))))))))

/-- `net_paused`'s condition (its source's occurrence `o`). -/
def X_net_paused (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_inactivation)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.network_inactivation e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_inactivation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_inactivation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_inactivation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_inactivation e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (TimedOut {e.alarm_signals} (600.0 : ℝ) u) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_lost) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_lost e.incomingBuffer e.elements u))))))))

/-- `cp_silenced`'s condition (its source's occurrence `o`). -/
def X_cp_silenced (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_inactivation)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.cp_inactivation e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_inactivation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_inactivation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_inactivation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_inactivation e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_lost) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_lost e.incomingBuffer e.elements u)))))))

/-- `net_silenced`'s condition (its source's occurrence `o`). -/
def X_net_silenced (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_inactivation)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.network_inactivation e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_inactivation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_inactivation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_inactivation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_inactivation e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_lost) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_lost e.incomingBuffer e.elements u)))))))

/-- `pause_ends`'s condition (its source's occurrence `o`). -/
def X_pause_ends (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.alarm_signals} (600.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.cp_inactivation) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.cp_inactivation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.network_inactivation) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.network_inactivation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (TimedOut
    {e.alarm_signals} (600.0 : ℝ) u) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.network_lost) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.network_lost e.incomingBuffer e.elements u))))))))

/-- `stop_paused`'s condition (its source's occurrence `o`). -/
def X_stop_paused (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_inactivation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_inactivation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_inactivation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_inactivation e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (TimedOut {e.alarm_signals} (600.0 : ℝ) u) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_lost) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_lost e.incomingBuffer e.elements u))))))))

/-- `stop_silenced`'s condition (its source's occurrence `o`). -/
def X_stop_silenced (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.cp_inactivation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.cp_inactivation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_inactivation) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_inactivation e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_lost) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_lost e.incomingBuffer e.elements u)))))))

/-- `network_lost_paused`'s condition (its source's occurrence `o`). -/
def X_network_lost_paused (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_lost) condNow)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.network_lost e.incomingBuffer e.elements condNow)))
    (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.cp_inactivation) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.cp_inactivation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.network_inactivation) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.network_inactivation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (TimedOut
    {e.alarm_signals} (600.0 : ℝ) u) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.network_lost) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.network_lost e.incomingBuffer e.elements u))))))))

/-- `network_lost_silenced`'s condition (its source's occurrence `o`). -/
def X_network_lost_silenced (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_lost) condNow)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.network_lost e.incomingBuffer e.elements condNow)))
    (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.cp_inactivation) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.cp_inactivation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.network_inactivation) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.network_inactivation e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.network_lost) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.network_lost e.incomingBuffer e.elements u)))))))

/-- `chosen/serban`:  << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) or ((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused) or (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)) or (((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)) and (not  ... >> -/
def «chosen/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice condNow) (enumItem
    "AlarmInactivation" "On")) (Assert.DSLOr.disj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Alarm_Signal_Thread e.choice condNow) (enumItem "AlarmInactivation" "Alarm_Paused"))
    (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice condNow) (enumItem "AlarmInactivation"
    "Audio_Paused"))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLEq.eq
    (Get e.Alarm_Signal_Thread e.choice condNow) (enumItem "AlarmInactivation" "On")))
    (Assert.DSLNot.neg (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice condNow) (enumItem
    "AlarmInactivation" "Alarm_Paused")))) (Assert.DSLNot.neg (Assert.DSLEq.eq (Get
    e.Alarm_Signal_Thread e.choice condNow) (enumItem "AlarmInactivation" "Audio_Paused")))))

/-- `lost_paused/serban`:  << (I[[Alarm_Signal_Thread::by_network,now]] = true) or (not (I[[Alarm_Signal_Thread::by_network,now]] = true)) >> -/
def «lost_paused/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.by_network condNow) trueItem)
    (Assert.DSLNot.neg (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.by_network condNow) trueItem))

/-- `go.1/W`:  << (AlarmInactivation::On) = AlarmInactivation::On >> -/
def «go.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "AlarmInactivation" "On") (enumItem "AlarmInactivation" "On")

/-- `go.2/Q`:  << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >> -/
def «go.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice condNow) (enumItem
    "AlarmInactivation" "On")) (Assert.DSLEq.eq (GetIn e.alarm_signals e.itm e.value condNow)
    (enumItem "AlarmInactivation" "On"))

/-- `go.2/W`:  << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On and (AlarmInactivation::On) = AlarmInactivation::On >> -/
def «go.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice condNow) (enumItem
    "AlarmInactivation" "On")) (Assert.DSLEq.eq (enumItem "AlarmInactivation" "On") (enumItem
    "AlarmInactivation" "On"))

/-- `pause/P`:  << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused) or (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused) >> -/
def «pause/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice condNow) (enumItem
    "AlarmInactivation" "Alarm_Paused")) (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice
    condNow) (enumItem "AlarmInactivation" "Audio_Paused"))

/-- `turn_off/P`:  << ((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)) and (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused))) and (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)) >> -/
def «turn_off/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLEq.eq (Get
    e.Alarm_Signal_Thread e.choice condNow) (enumItem "AlarmInactivation" "On"))) (Assert.DSLNot.neg
    (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice condNow) (enumItem "AlarmInactivation"
    "Alarm_Paused")))) (Assert.DSLNot.neg (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice
    condNow) (enumItem "AlarmInactivation" "Audio_Paused")))

/-- `stop_paused.1/Q`:  << stop_button_pressed@now >> -/
def «stop_paused.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.stop_button_pressed) condNow

/-- `network_lost_paused.1/Q`:  << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused) and network_lost@now >> -/
def «network_lost_paused.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice
    condNow) (enumItem "AlarmInactivation" "Alarm_Paused")) (Assert.DSLEq.eq (Get
    e.Alarm_Signal_Thread e.choice condNow) (enumItem "AlarmInactivation" "Audio_Paused")))
    (interpAt (Assert.DSLCond.toCond e.network_lost) condNow)

/-- `reactivate_paused/P`:  << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused) and (I[[Alarm_Signal_Thread::by_network,now]] = true) >> -/
def «reactivate_paused/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice
    condNow) (enumItem "AlarmInactivation" "Alarm_Paused")) (Assert.DSLEq.eq (Get
    e.Alarm_Signal_Thread e.choice condNow) (enumItem "AlarmInactivation" "Audio_Paused")))
    (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.by_network condNow) trueItem)

/-- `network_lost_silenced.1/Q`:  << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)) and network_lost@now >> -/
def «network_lost_silenced.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice
    condNow) (enumItem "AlarmInactivation" "On"))) (interpAt (Assert.DSLCond.toCond e.network_lost)
    condNow)

/-- `reactivate_silenced/P`:  << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)) and (I[[Alarm_Signal_Thread::by_network,now]] = true) >> -/
def «reactivate_silenced/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread e.choice
    condNow) (enumItem "AlarmInactivation" "On"))) (Assert.DSLEq.eq (Get e.Alarm_Signal_Thread
    e.by_network condNow) trueItem)

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `go.1`:  `assign choice := iPCA_Types::AlarmInactivation::On` does. -/
def «sem:go.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1/W» e) (birth a) → (M_sounding e) (effectiveEnd a))

/-- What a performance `a` of `go.2`:  `assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On` does. -/
def «sem:go.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2/W» e) (birth a) → («go.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `go.3`:  `send alarm_signals.itm via alarm_signals` does. -/
def «sem:go.3» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2/Q» e) (birth a) → («go.2/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm_signals (effectiveEnd a)

/-- What a performance `a` of `go`:  `first start; then assign choice := iPCA_Types::AlarmInactivation::On { @Assert{k` does. -/
def «sem:go» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart (fun _ => True) a a1 ∧ Carry (M_sounding e) a1 a2 ∧ Carry («go.2/Q» e) a2 a3 ∧ CarryDone (M_sounding e) a3 a ∧
    «sem:go.1» e a1 ∧ «sem:go.2» e a2 ∧ «sem:go.3» e a3

/-- What a performance `a` of `cp_sounding`:  `first start; then accept AadlEvent via cp_inactivation { @Assert{k=AssertKind::p` does. -/
def «sem:cp_sounding» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `net_sounding`:  `first start; then accept AadlEvent via network_inactivation { @Assert{k=AssertKi` does. -/
def «sem:net_sounding» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `cp_paused`:  `first start; then accept AadlEvent via cp_inactivation { @Assert{k=AssertKind::p` does. -/
def «sem:cp_paused» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `net_paused`:  `first start; then accept AadlEvent via network_inactivation { @Assert{k=AssertKi` does. -/
def «sem:net_paused» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `cp_silenced`:  `first start; then accept AadlEvent via cp_inactivation { @Assert{k=AssertKind::p` does. -/
def «sem:cp_silenced» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `net_silenced`:  `first start; then accept AadlEvent via network_inactivation { @Assert{k=AssertKi` does. -/
def «sem:net_silenced» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `turn_on.1`:  `assign alarm_signals.itm.value := choice` does. -/
def «sem:turn_on.1» (e : Env) (a : Occurrence) : Prop :=
  ((M_sounding e) (birth a) → (M_sounding e) (effectiveEnd a))

/-- What a performance `a` of `turn_on.2`:  `send alarm_signals.itm via alarm_signals` does. -/
def «sem:turn_on.2» (e : Env) (a : Occurrence) : Prop :=
  ((M_sounding e) (birth a) → (M_sounding e) (effectiveEnd a)) ∧ Occurs e.alarm_signals (effectiveEnd a)

/-- What a performance `a` of `turn_on`:  `first start; then assign alarm_signals.itm.value := choice { @Assert{k=AssertKin` does. -/
def «sem:turn_on» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart (M_sounding e) a a1 ∧ Carry (M_sounding e) a1 a2 ∧ CarryDone (M_sounding e) a2 a ∧
    «sem:turn_on.1» e a1 ∧ «sem:turn_on.2» e a2

/-- What a performance `a` of `pause.2`:  `assign alarm_signals.itm.value := choice` does. -/
def «sem:pause.2» (e : Env) (a : Occurrence) : Prop :=
  ((M_paused e) (birth a) → (M_paused e) (effectiveEnd a))

/-- What a performance `a` of `pause.3`:  `send alarm_signals.itm via alarm_signals` does. -/
def «sem:pause.3» (e : Env) (a : Occurrence) : Prop :=
  ((M_paused e) (birth a) → (M_paused e) (effectiveEnd a)) ∧ Occurs e.alarm_signals (effectiveEnd a)

/-- What a performance `a` of `pause`:  `first start; then assign alarm_signals.itm.value := choice { @Assert{k=AssertKin` does. -/
def «sem:pause» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart (M_paused e) a a1 ∧ Carry (M_paused e) a1 a2 ∧ CarryDone (M_paused e) a2 a ∧
    «sem:pause.2» e a1 ∧ «sem:pause.3» e a2

/-- What a performance `a` of `turn_off.2`:  `assign alarm_signals.itm.value := choice` does. -/
def «sem:turn_off.2» (e : Env) (a : Occurrence) : Prop :=
  ((M_silenced e) (birth a) → (M_silenced e) (effectiveEnd a))

/-- What a performance `a` of `turn_off.3`:  `send alarm_signals.itm via alarm_signals` does. -/
def «sem:turn_off.3» (e : Env) (a : Occurrence) : Prop :=
  ((M_silenced e) (birth a) → (M_silenced e) (effectiveEnd a)) ∧ Occurs e.alarm_signals (effectiveEnd a)

/-- What a performance `a` of `turn_off`:  `first start; then assign alarm_signals.itm.value := choice { @Assert{k=AssertKin` does. -/
def «sem:turn_off» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart (M_silenced e) a a1 ∧ Carry (M_silenced e) a1 a2 ∧ CarryDone (M_silenced e) a2 a ∧
    «sem:turn_off.2» e a1 ∧ «sem:turn_off.3» e a2

/-- What a performance `a` of `pause_ends.1`:  `assign choice := iPCA_Types::AlarmInactivation::On` does. -/
def «sem:pause_ends.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1/W» e) (birth a) → (M_sounding e) (effectiveEnd a))

/-- What a performance `a` of `pause_ends.2`:  `assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On` does. -/
def «sem:pause_ends.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2/W» e) (birth a) → («go.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pause_ends.3`:  `send alarm_signals.itm via alarm_signals` does. -/
def «sem:pause_ends.3» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2/Q» e) (birth a) → («go.2/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm_signals (effectiveEnd a)

/-- What a performance `a` of `pause_ends`:  `first start; then assign choice := iPCA_Types::AlarmInactivation::On { @Assert{k` does. -/
def «sem:pause_ends» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («go.1/W» e) a a1 ∧ Carry (M_sounding e) a1 a2 ∧ Carry («go.2/Q» e) a2 a3 ∧ CarryDone (M_sounding e) a3 a ∧
    «sem:pause_ends.1» e a1 ∧ «sem:pause_ends.2» e a2 ∧ «sem:pause_ends.3» e a3

/-- What a performance `a` of `stop_paused.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:stop_paused.1» (e : Env) (a : Occurrence) : Prop :=
  ((«stop_paused.1/Q» e) (birth a) → («stop_paused.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_paused.2`:  `assign choice := iPCA_Types::AlarmInactivation::On` does. -/
def «sem:stop_paused.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1/W» e) (birth a) → (M_sounding e) (effectiveEnd a))

/-- What a performance `a` of `stop_paused.3`:  `assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On` does. -/
def «sem:stop_paused.3» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2/W» e) (birth a) → («go.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_paused.4`:  `send alarm_signals.itm via alarm_signals` does. -/
def «sem:stop_paused.4» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2/Q» e) (birth a) → («go.2/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm_signals (effectiveEnd a)

/-- What a performance `a` of `stop_paused`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:stop_paused» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («stop_paused.1/Q» e) a a1 ∧ Carry («stop_paused.1/Q» e) a1 a2 ∧ Carry (M_sounding e) a2 a3 ∧ Carry («go.2/Q» e) a3 a4 ∧ CarryDone (M_sounding e) a4 a ∧
    «sem:stop_paused.1» e a1 ∧ «sem:stop_paused.2» e a2 ∧ «sem:stop_paused.3» e a3 ∧ «sem:stop_paused.4» e a4

/-- What a performance `a` of `stop_silenced.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:stop_silenced.1» (e : Env) (a : Occurrence) : Prop :=
  ((«stop_paused.1/Q» e) (birth a) → («stop_paused.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_silenced.2`:  `assign choice := iPCA_Types::AlarmInactivation::On` does. -/
def «sem:stop_silenced.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1/W» e) (birth a) → (M_sounding e) (effectiveEnd a))

/-- What a performance `a` of `stop_silenced.3`:  `assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On` does. -/
def «sem:stop_silenced.3» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2/W» e) (birth a) → («go.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `stop_silenced.4`:  `send alarm_signals.itm via alarm_signals` does. -/
def «sem:stop_silenced.4» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2/Q» e) (birth a) → («go.2/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm_signals (effectiveEnd a)

/-- What a performance `a` of `stop_silenced`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:stop_silenced» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («stop_paused.1/Q» e) a a1 ∧ Carry («stop_paused.1/Q» e) a1 a2 ∧ Carry (M_sounding e) a2 a3 ∧ Carry («go.2/Q» e) a3 a4 ∧ CarryDone (M_sounding e) a4 a ∧
    «sem:stop_silenced.1» e a1 ∧ «sem:stop_silenced.2» e a2 ∧ «sem:stop_silenced.3» e a3 ∧ «sem:stop_silenced.4» e a4

/-- What a performance `a` of `network_lost_paused.1`:  `accept AadlEvent via network_lost` does. -/
def «sem:network_lost_paused.1» (e : Env) (a : Occurrence) : Prop :=
  ((«network_lost_paused.1/Q» e) (birth a) → («network_lost_paused.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_lost_paused`:  `first start; then accept AadlEvent via network_lost { @Assert{k=AssertKind::post` does. -/
def «sem:network_lost_paused» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («network_lost_paused.1/Q» e) a a1 ∧ CarryDone («network_lost_paused.1/Q» e) a1 a ∧
    «sem:network_lost_paused.1» e a1

/-- What a performance `a` of `reactivate_paused.1`:  `assign choice := iPCA_Types::AlarmInactivation::On` does. -/
def «sem:reactivate_paused.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1/W» e) (birth a) → (M_sounding e) (effectiveEnd a))

/-- What a performance `a` of `reactivate_paused.2`:  `assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On` does. -/
def «sem:reactivate_paused.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2/W» e) (birth a) → («go.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reactivate_paused.3`:  `send alarm_signals.itm via alarm_signals` does. -/
def «sem:reactivate_paused.3» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2/Q» e) (birth a) → («go.2/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm_signals (effectiveEnd a)

/-- What a performance `a` of `reactivate_paused`:  `first start; then assign choice := iPCA_Types::AlarmInactivation::On { @Assert{k` does. -/
def «sem:reactivate_paused» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («reactivate_paused/P» e) a a1 ∧ Carry (M_sounding e) a1 a2 ∧ Carry («go.2/Q» e) a2 a3 ∧ CarryDone (M_sounding e) a3 a ∧
    «sem:reactivate_paused.1» e a1 ∧ «sem:reactivate_paused.2» e a2 ∧ «sem:reactivate_paused.3» e a3

/-- What a performance `a` of `network_lost_silenced.1`:  `accept AadlEvent via network_lost` does. -/
def «sem:network_lost_silenced.1» (e : Env) (a : Occurrence) : Prop :=
  ((«network_lost_silenced.1/Q» e) (birth a) → («network_lost_silenced.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `network_lost_silenced`:  `first start; then accept AadlEvent via network_lost { @Assert{k=AssertKind::post` does. -/
def «sem:network_lost_silenced» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («network_lost_silenced.1/Q» e) a a1 ∧ CarryDone («network_lost_silenced.1/Q» e) a1 a ∧
    «sem:network_lost_silenced.1» e a1

/-- What a performance `a` of `reactivate_silenced.1`:  `assign choice := iPCA_Types::AlarmInactivation::On` does. -/
def «sem:reactivate_silenced.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1/W» e) (birth a) → (M_sounding e) (effectiveEnd a))

/-- What a performance `a` of `reactivate_silenced.2`:  `assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On` does. -/
def «sem:reactivate_silenced.2» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2/W» e) (birth a) → («go.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `reactivate_silenced.3`:  `send alarm_signals.itm via alarm_signals` does. -/
def «sem:reactivate_silenced.3» (e : Env) (a : Occurrence) : Prop :=
  ((«go.2/Q» e) (birth a) → («go.2/Q» e) (effectiveEnd a)) ∧ Occurs e.alarm_signals (effectiveEnd a)

/-- What a performance `a` of `reactivate_silenced`:  `first start; then assign choice := iPCA_Types::AlarmInactivation::On { @Assert{k` does. -/
def «sem:reactivate_silenced» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («reactivate_silenced/P» e) a a1 ∧ Carry (M_sounding e) a1 a2 ∧ Carry («go.2/Q» e) a2 a3 ∧ CarryDone (M_sounding e) a3 a ∧
    «sem:reactivate_silenced.1» e a1 ∧ «sem:reactivate_silenced.2» e a2 ∧ «sem:reactivate_silenced.3» e a3

open ASG_2.Alarm_Signal_Thread.i in
section
theorem «tri:go.1» (e : Env) (a : Occurrence) (h : «sem:go.1» e a) :
    Triple (fun _ => True) a (M_sounding e) :=
  reduce_assignment h (fun t h => («go.1.1» _ _ _ (e.assume t)))

theorem «tri:go.2» (e : Env) (a : Occurrence) (h : «sem:go.2» e a) :
    Triple (M_sounding e) a («go.2/Q» e) :=
  reduce_assignment h (fun t h => («go.2.1» _ _ _ _ (e.assume t) h))

theorem «tri:go.3» (e : Env) (a : Occurrence) (h : «sem:go.3» e a) :
    Triple («go.2/Q» e) a (M_sounding e) :=
  (reduce_send_event_port (M := («go.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («go.3.1» _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:go» (e : Env) (a : Occurrence) (h : «sem:go» e a) :
    Triple (fun _ => True) a (M_sounding e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_one («tri:go.1» e a1 hs1)) hc1 («tri:go.2» e a2 hs2)) hc2 («tri:go.3» e a3 hs3))
       hd (fun _ h => h)

theorem «tri:cp_sounding» (e : Env) (a : Occurrence) (h : «sem:cp_sounding» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:net_sounding» (e : Env) (a : Occurrence) (h : «sem:net_sounding» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:cp_paused» (e : Env) (a : Occurrence) (h : «sem:cp_paused» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:net_paused» (e : Env) (a : Occurrence) (h : «sem:net_paused» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:cp_silenced» (e : Env) (a : Occurrence) (h : «sem:cp_silenced» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:net_silenced» (e : Env) (a : Occurrence) (h : «sem:net_silenced» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:turn_on.1» (e : Env) (a : Occurrence) (h : «sem:turn_on.1» e a) :
    Triple (M_sounding e) a (M_sounding e) :=
  reduce_assignment h (fun t h => («turn_on.1.1» _ _ _ _ (e.assume t) h))

theorem «tri:turn_on.2» (e : Env) (a : Occurrence) (h : «sem:turn_on.2» e a) :
    Triple (M_sounding e) a (M_sounding e) :=
  (reduce_send_event_port (M := (M_sounding e)) h.1 h.2 (fun _ h => h)
    (fun t h => («turn_on.2.1» _ _ _ _ _ (e.assume t) h))).1

theorem «tri:turn_on» (e : Env) (a : Occurrence) (h : «sem:turn_on» e a) :
    Triple (M_sounding e) a (M_sounding e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:turn_on.1» e a1 hs1)) hc1 («tri:turn_on.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:pause.2» (e : Env) (a : Occurrence) (h : «sem:pause.2» e a) :
    Triple (M_paused e) a (M_paused e) :=
  reduce_assignment h (fun t h => («pause.2.1» _ _ _ _ (e.assume t) h))

theorem «tri:pause.3» (e : Env) (a : Occurrence) (h : «sem:pause.3» e a) :
    Triple (M_paused e) a (M_paused e) :=
  (reduce_send_event_port (M := (M_paused e)) h.1 h.2 (fun _ h => h)
    (fun t h => («pause.3.1» _ _ _ _ _ (e.assume t) h))).1

theorem «tri:pause» (e : Env) (a : Occurrence) (h : «sem:pause» e a) :
    Triple («pause/P» e) a (M_paused e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun t h => («pause.1» _ _ _ _ (e.assume t) h)) hst
       (span_step (span_one («tri:pause.2» e a1 hs1)) hc1 («tri:pause.3» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:turn_off.2» (e : Env) (a : Occurrence) (h : «sem:turn_off.2» e a) :
    Triple (M_silenced e) a (M_silenced e) :=
  reduce_assignment h (fun t h => («turn_off.2.1» _ _ _ _ (e.assume t) h))

theorem «tri:turn_off.3» (e : Env) (a : Occurrence) (h : «sem:turn_off.3» e a) :
    Triple (M_silenced e) a (M_silenced e) :=
  (reduce_send_event_port (M := (M_silenced e)) h.1 h.2 (fun _ h => h)
    (fun t h => («turn_off.3.1» _ _ _ _ _ (e.assume t) h))).1

theorem «tri:turn_off» (e : Env) (a : Occurrence) (h : «sem:turn_off» e a) :
    Triple («turn_off/P» e) a (M_silenced e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun t h => («turn_off.1» _ _ _ _ (e.assume t) h)) hst
       (span_step (span_one («tri:turn_off.2» e a1 hs1)) hc1 («tri:turn_off.3» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:pause_ends.1» (e : Env) (a : Occurrence) (h : «sem:pause_ends.1» e a) :
    Triple («go.1/W» e) a (M_sounding e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:pause_ends.2» (e : Env) (a : Occurrence) (h : «sem:pause_ends.2» e a) :
    Triple (M_sounding e) a («go.2/Q» e) :=
  reduce_assignment h (fun t h => («pause_ends.2.1» _ _ _ _ (e.assume t) h))

theorem «tri:pause_ends.3» (e : Env) (a : Occurrence) (h : «sem:pause_ends.3» e a) :
    Triple («go.2/Q» e) a (M_sounding e) :=
  (reduce_send_event_port (M := («go.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («pause_ends.3.1» _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:pause_ends» (e : Env) (a : Occurrence) (h : «sem:pause_ends» e a) :
    Triple («go.1/W» e) a (M_sounding e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_one («tri:pause_ends.1» e a1 hs1)) hc1 («tri:pause_ends.2» e a2 hs2)) hc2 («tri:pause_ends.3» e a3 hs3))
       hd (fun _ h => h)

theorem «tri:stop_paused.1» (e : Env) (a : Occurrence) (h : «sem:stop_paused.1» e a) :
    Triple («stop_paused.1/Q» e) a («stop_paused.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:stop_paused.2» (e : Env) (a : Occurrence) (h : «sem:stop_paused.2» e a) :
    Triple («stop_paused.1/Q» e) a (M_sounding e) :=
  reduce_assignment h (fun t h => («stop_paused.2.1» _ _ _ _ (e.assume t) h))

theorem «tri:stop_paused.3» (e : Env) (a : Occurrence) (h : «sem:stop_paused.3» e a) :
    Triple (M_sounding e) a («go.2/Q» e) :=
  reduce_assignment h (fun t h => («stop_paused.3.1» _ _ _ _ (e.assume t) h))

theorem «tri:stop_paused.4» (e : Env) (a : Occurrence) (h : «sem:stop_paused.4» e a) :
    Triple («go.2/Q» e) a (M_sounding e) :=
  (reduce_send_event_port (M := («go.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («stop_paused.4.1» _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:stop_paused» (e : Env) (a : Occurrence) (h : «sem:stop_paused» e a) :
    Triple («stop_paused.1/Q» e) a (M_sounding e) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_one («tri:stop_paused.1» e a1 hs1)) hc1 («tri:stop_paused.2» e a2 hs2)) hc2 («tri:stop_paused.3» e a3 hs3)) hc3 («tri:stop_paused.4» e a4 hs4))
       hd (fun _ h => h)

theorem «tri:stop_silenced.1» (e : Env) (a : Occurrence) (h : «sem:stop_silenced.1» e a) :
    Triple («stop_paused.1/Q» e) a («stop_paused.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:stop_silenced.2» (e : Env) (a : Occurrence) (h : «sem:stop_silenced.2» e a) :
    Triple («stop_paused.1/Q» e) a (M_sounding e) :=
  reduce_assignment h (fun t h => («stop_silenced.2.1» _ _ _ _ (e.assume t) h))

theorem «tri:stop_silenced.3» (e : Env) (a : Occurrence) (h : «sem:stop_silenced.3» e a) :
    Triple (M_sounding e) a («go.2/Q» e) :=
  reduce_assignment h (fun t h => («stop_silenced.3.1» _ _ _ _ (e.assume t) h))

theorem «tri:stop_silenced.4» (e : Env) (a : Occurrence) (h : «sem:stop_silenced.4» e a) :
    Triple («go.2/Q» e) a (M_sounding e) :=
  (reduce_send_event_port (M := («go.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («stop_silenced.4.1» _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:stop_silenced» (e : Env) (a : Occurrence) (h : «sem:stop_silenced» e a) :
    Triple («stop_paused.1/Q» e) a (M_sounding e) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_one («tri:stop_silenced.1» e a1 hs1)) hc1 («tri:stop_silenced.2» e a2 hs2)) hc2 («tri:stop_silenced.3» e a3 hs3)) hc3 («tri:stop_silenced.4» e a4 hs4))
       hd (fun _ h => h)

theorem «tri:network_lost_paused.1» (e : Env) (a : Occurrence) (h : «sem:network_lost_paused.1» e a) :
    Triple («network_lost_paused.1/Q» e) a («network_lost_paused.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:network_lost_paused» (e : Env) (a : Occurrence) (h : «sem:network_lost_paused» e a) :
    Triple («network_lost_paused.1/Q» e) a (M_paused e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:network_lost_paused.1» e a1 hs1))
       hd (fun t h => («network_lost_paused.2» _ _ _ _ _ (e.assume t) h))

theorem «tri:reactivate_paused.1» (e : Env) (a : Occurrence) (h : «sem:reactivate_paused.1» e a) :
    Triple («reactivate_paused/P» e) a (M_sounding e) :=
  reduce_assignment h (fun t h => («reactivate_paused.1.1» _ _ _ _ (e.assume t) h))

theorem «tri:reactivate_paused.2» (e : Env) (a : Occurrence) (h : «sem:reactivate_paused.2» e a) :
    Triple (M_sounding e) a («go.2/Q» e) :=
  reduce_assignment h (fun t h => («reactivate_paused.2.1» _ _ _ _ (e.assume t) h))

theorem «tri:reactivate_paused.3» (e : Env) (a : Occurrence) (h : «sem:reactivate_paused.3» e a) :
    Triple («go.2/Q» e) a (M_sounding e) :=
  (reduce_send_event_port (M := («go.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («reactivate_paused.3.1» _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:reactivate_paused» (e : Env) (a : Occurrence) (h : «sem:reactivate_paused» e a) :
    Triple («reactivate_paused/P» e) a (M_sounding e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_one («tri:reactivate_paused.1» e a1 hs1)) hc1 («tri:reactivate_paused.2» e a2 hs2)) hc2 («tri:reactivate_paused.3» e a3 hs3))
       hd (fun _ h => h)

theorem «tri:network_lost_silenced.1» (e : Env) (a : Occurrence) (h : «sem:network_lost_silenced.1» e a) :
    Triple («network_lost_silenced.1/Q» e) a («network_lost_silenced.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:network_lost_silenced» (e : Env) (a : Occurrence) (h : «sem:network_lost_silenced» e a) :
    Triple («network_lost_silenced.1/Q» e) a (M_silenced e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:network_lost_silenced.1» e a1 hs1))
       hd (fun t h => («network_lost_silenced.2» _ _ _ _ _ (e.assume t) h))

theorem «tri:reactivate_silenced.1» (e : Env) (a : Occurrence) (h : «sem:reactivate_silenced.1» e a) :
    Triple («reactivate_silenced/P» e) a (M_sounding e) :=
  reduce_assignment h (fun t h => («reactivate_silenced.1.1» _ _ _ _ (e.assume t) h))

theorem «tri:reactivate_silenced.2» (e : Env) (a : Occurrence) (h : «sem:reactivate_silenced.2» e a) :
    Triple (M_sounding e) a («go.2/Q» e) :=
  reduce_assignment h (fun t h => («reactivate_silenced.2.1» _ _ _ _ (e.assume t) h))

theorem «tri:reactivate_silenced.3» (e : Env) (a : Occurrence) (h : «sem:reactivate_silenced.3» e a) :
    Triple («go.2/Q» e) a (M_sounding e) :=
  (reduce_send_event_port (M := («go.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («reactivate_silenced.3.1» _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:reactivate_silenced» (e : Env) (a : Occurrence) (h : «sem:reactivate_silenced» e a) :
    Triple («reactivate_silenced/P» e) a (M_sounding e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_one («tri:reactivate_silenced.1» e a1 hs1)) hc1 («tri:reactivate_silenced.2» e a2 hs2)) hc2 («tri:reactivate_silenced.3» e a3 hs3))
       hd (fun _ h => h)

/-! ### Reaching each send:  a performance of each node above it, its P true when it starts,
sends, with the port's guaranty true when the send starts -/

theorem «out:go.3@go.3» (e : Env) (a : Occurrence) (h : «sem:go.3» e a) (hP : («go.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:go.3@go» (e : Env) (a : Occurrence) (h : «sem:go» e a) (hP : (fun _ => True) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:go.1» e a1 hs1 p1)
     have p3 := hc2 («tri:go.2» e a2 hs2 p2)
     exact «out:go.3@go.3» e a3 hs3 p3

theorem «out:turn_on.2@turn_on.2» (e : Env) (a : Occurrence) (h : «sem:turn_on.2» e a) (hP : (M_sounding e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:turn_on.2@turn_on» (e : Env) (a : Occurrence) (h : «sem:turn_on» e a) (hP : (M_sounding e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:turn_on.1» e a1 hs1 p1)
     exact «out:turn_on.2@turn_on.2» e a2 hs2 p2

theorem «out:pause.3@pause.3» (e : Env) (a : Occurrence) (h : «sem:pause.3» e a) (hP : (M_paused e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:pause.3@pause» (e : Env) (a : Occurrence) (h : «sem:pause» e a) (hP : («pause/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun t h => («pause.1» _ _ _ _ (e.assume t) h)) _ hP)
     have p2 := hc1 («tri:pause.2» e a1 hs1 p1)
     exact «out:pause.3@pause.3» e a2 hs2 p2

theorem «out:turn_off.3@turn_off.3» (e : Env) (a : Occurrence) (h : «sem:turn_off.3» e a) (hP : (M_silenced e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:turn_off.3@turn_off» (e : Env) (a : Occurrence) (h : «sem:turn_off» e a) (hP : («turn_off/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst ((fun t h => («turn_off.1» _ _ _ _ (e.assume t) h)) _ hP)
     have p2 := hc1 («tri:turn_off.2» e a1 hs1 p1)
     exact «out:turn_off.3@turn_off.3» e a2 hs2 p2

theorem «out:pause_ends.3@pause_ends.3» (e : Env) (a : Occurrence) (h : «sem:pause_ends.3» e a) (hP : («go.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:pause_ends.3@pause_ends» (e : Env) (a : Occurrence) (h : «sem:pause_ends» e a) (hP : («go.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:pause_ends.1» e a1 hs1 p1)
     have p3 := hc2 («tri:pause_ends.2» e a2 hs2 p2)
     exact «out:pause_ends.3@pause_ends.3» e a3 hs3 p3

theorem «out:stop_paused.4@stop_paused.4» (e : Env) (a : Occurrence) (h : «sem:stop_paused.4» e a) (hP : («go.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:stop_paused.4@stop_paused» (e : Env) (a : Occurrence) (h : «sem:stop_paused» e a) (hP : («stop_paused.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:stop_paused.1» e a1 hs1 p1)
     have p3 := hc2 («tri:stop_paused.2» e a2 hs2 p2)
     have p4 := hc3 («tri:stop_paused.3» e a3 hs3 p3)
     exact «out:stop_paused.4@stop_paused.4» e a4 hs4 p4

theorem «out:stop_silenced.4@stop_silenced.4» (e : Env) (a : Occurrence) (h : «sem:stop_silenced.4» e a) (hP : («go.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:stop_silenced.4@stop_silenced» (e : Env) (a : Occurrence) (h : «sem:stop_silenced» e a) (hP : («stop_paused.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:stop_silenced.1» e a1 hs1 p1)
     have p3 := hc2 («tri:stop_silenced.2» e a2 hs2 p2)
     have p4 := hc3 («tri:stop_silenced.3» e a3 hs3 p3)
     exact «out:stop_silenced.4@stop_silenced.4» e a4 hs4 p4

theorem «out:reactivate_paused.3@reactivate_paused.3» (e : Env) (a : Occurrence) (h : «sem:reactivate_paused.3» e a) (hP : («go.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:reactivate_paused.3@reactivate_paused» (e : Env) (a : Occurrence) (h : «sem:reactivate_paused» e a) (hP : («reactivate_paused/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:reactivate_paused.1» e a1 hs1 p1)
     have p3 := hc2 («tri:reactivate_paused.2» e a2 hs2 p2)
     exact «out:reactivate_paused.3@reactivate_paused.3» e a3 hs3 p3

theorem «out:reactivate_silenced.3@reactivate_silenced.3» (e : Env) (a : Occurrence) (h : «sem:reactivate_silenced.3» e a) (hP : («go.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:reactivate_silenced.3@reactivate_silenced» (e : Env) (a : Occurrence) (h : «sem:reactivate_silenced» e a) (hP : («reactivate_silenced/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:reactivate_silenced.1» e a1 hs1 p1)
     have p3 := hc2 («tri:reactivate_silenced.2» e a2 hs2 p2)
     exact «out:reactivate_silenced.3@reactivate_silenced.3» e a3 hs3 p3

end

/-! ## Its state machine -/

inductive State | powerOn | sounding | chosen | paused | silenced | lost_paused | lost_silenced

inductive Trans
  | go
  | cp_sounding
  | net_sounding
  | cp_paused
  | net_paused
  | cp_silenced
  | net_silenced
  | turn_on
  | pause
  | turn_off
  | pause_ends
  | stop_paused
  | stop_silenced
  | network_lost_paused
  | reactivate_paused
  | keep_paused
  | network_lost_silenced
  | reactivate_silenced
  | keep_silenced

def assertion (e : Env) : State → Condition
  | .powerOn => (fun _ => True)
  | .sounding => (M_sounding e)
  | .chosen => (fun _ => True)
  | .paused => (M_paused e)
  | .silenced => (M_silenced e)
  | .lost_paused => (M_paused e)
  | .lost_silenced => (M_silenced e)

def source : Trans → State
  | .go => .powerOn
  | .cp_sounding => .sounding
  | .net_sounding => .sounding
  | .cp_paused => .paused
  | .net_paused => .paused
  | .cp_silenced => .silenced
  | .net_silenced => .silenced
  | .turn_on => .chosen
  | .pause => .chosen
  | .turn_off => .chosen
  | .pause_ends => .paused
  | .stop_paused => .paused
  | .stop_silenced => .silenced
  | .network_lost_paused => .paused
  | .reactivate_paused => .lost_paused
  | .keep_paused => .lost_paused
  | .network_lost_silenced => .silenced
  | .reactivate_silenced => .lost_silenced
  | .keep_silenced => .lost_silenced

def target : Trans → State
  | .go => .sounding
  | .cp_sounding => .chosen
  | .net_sounding => .chosen
  | .cp_paused => .chosen
  | .net_paused => .chosen
  | .cp_silenced => .chosen
  | .net_silenced => .chosen
  | .turn_on => .sounding
  | .pause => .paused
  | .turn_off => .silenced
  | .pause_ends => .sounding
  | .stop_paused => .sounding
  | .stop_silenced => .sounding
  | .network_lost_paused => .lost_paused
  | .reactivate_paused => .sounding
  | .keep_paused => .paused
  | .network_lost_silenced => .lost_silenced
  | .reactivate_silenced => .sounding
  | .keep_silenced => .silenced

def condition (e : Env) : Trans → Occurrence → Condition
  | .go, _ => (fun _ => True)
  | .cp_sounding, o => (X_cp_sounding e o)
  | .net_sounding, o => (X_net_sounding e o)
  | .cp_paused, o => (X_cp_paused e o)
  | .net_paused, o => (X_net_paused e o)
  | .cp_silenced, o => (X_cp_silenced e o)
  | .net_silenced, o => (X_net_silenced e o)
  | .turn_on, _ => (X_turn_on e)
  | .pause, _ => (X_pause e)
  | .turn_off, _ => (X_turn_off e)
  | .pause_ends, o => (X_pause_ends e o)
  | .stop_paused, o => (X_stop_paused e o)
  | .stop_silenced, o => (X_stop_silenced e o)
  | .network_lost_paused, o => (X_network_lost_paused e o)
  | .reactivate_paused, _ => (X_reactivate_paused e)
  | .keep_paused, _ => (X_keep_paused e)
  | .network_lost_silenced, o => (X_network_lost_silenced e o)
  | .reactivate_silenced, _ => (X_reactivate_silenced e)
  | .keep_silenced, _ => (X_keep_silenced e)

def complete : State → Prop
  | .powerOn => False
  | .sounding => True
  | .chosen => False
  | .paused => True
  | .silenced => True
  | .lost_paused => False
  | .lost_silenced => False

def execution : State → Prop
  | .powerOn => True
  | .sounding => False
  | .chosen => True
  | .paused => False
  | .silenced => False
  | .lost_paused => True
  | .lost_silenced => True

/-- What a performance `a` of each transition does:  its effect `eff`, what its precondition
gives at the dispatch carried to `eff`'s start, and what each of `eff`'s actions does. -/
def performs (e : Env) : Trans → Occurrence → Occurrence → Prop
  | .go, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:go» e eff
  | .cp_sounding, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:cp_sounding» e eff
  | .net_sounding, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:net_sounding» e eff
  | .cp_paused, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:cp_paused» e eff
  | .net_paused, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:net_paused» e eff
  | .cp_silenced, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:cp_silenced» e eff
  | .net_silenced, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:net_silenced» e eff
  | .turn_on, _, a => ∃ eff : Occurrence, CarryTest (M_sounding e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:turn_on» e eff
  | .pause, _, a => ∃ eff : Occurrence, CarryTest («pause/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:pause» e eff
  | .turn_off, _, a => ∃ eff : Occurrence, CarryTest («turn_off/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:turn_off» e eff
  | .pause_ends, _, a => ∃ eff : Occurrence, CarryTest («go.1/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:pause_ends» e eff
  | .stop_paused, _, a => ∃ eff : Occurrence, CarryTest («stop_paused.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:stop_paused» e eff
  | .stop_silenced, _, a => ∃ eff : Occurrence, CarryTest («stop_paused.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:stop_silenced» e eff
  | .network_lost_paused, _, a => ∃ eff : Occurrence, CarryTest («network_lost_paused.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:network_lost_paused» e eff
  | .reactivate_paused, _, a => ∃ eff : Occurrence, CarryTest («reactivate_paused/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:reactivate_paused» e eff
  | .keep_paused, _, a => (M_paused e) (birth a) → (M_paused e) (effectiveEnd a)
  | .network_lost_silenced, _, a => ∃ eff : Occurrence, CarryTest («network_lost_silenced.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:network_lost_silenced» e eff
  | .reactivate_silenced, _, a => ∃ eff : Occurrence, CarryTest («reactivate_silenced/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:reactivate_silenced» e eff
  | .keep_silenced, _, a => (M_silenced e) (birth a) → (M_silenced e) (effectiveEnd a)

/-- Alarm_Signal_Thread.i's state machine as `PO.Machine` sees it. -/
def machine (e : Env) : Machine where
  State := State
  Trans := Trans
  assertion := assertion e
  dispatch := assertion e
  invariant := (fun _ => True)
  complete := complete
  execution := execution
  source := source
  target := target
  condition := condition e
  performs := performs e

/-! ## Its VCs, from its obligations -/

open ASG_2.Alarm_Signal_Thread.i in
theorem vc_transition (e : Env) (τ : Trans) (o a : Occurrence) (hp : performs e τ o a) :
    Triple ((machine e).pre τ o) a (assertion e (target τ)) := by
  cases τ
  · -- go:  powerOn -> sounding
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.go o t → (fun _ => True) t := fun t h => h.2
    exact fun hP => he ▸ «tri:go» e eff hs (hc (hpre _ hP))
  · -- cp_sounding:  sounding -> chosen
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.cp_sounding o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:cp_sounding» e eff hs (hc (hpre _ hP))
  · -- net_sounding:  sounding -> chosen
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.net_sounding o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:net_sounding» e eff hs (hc (hpre _ hP))
  · -- cp_paused:  paused -> chosen
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.cp_paused o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:cp_paused» e eff hs (hc (hpre _ hP))
  · -- net_paused:  paused -> chosen
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.net_paused o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:net_paused» e eff hs (hc (hpre _ hP))
  · -- cp_silenced:  silenced -> chosen
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.cp_silenced o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:cp_silenced» e eff hs (hc (hpre _ hP))
  · -- net_silenced:  silenced -> chosen
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.net_silenced o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:net_silenced» e eff hs (hc (hpre _ hP))
  · -- turn_on:  chosen -> sounding
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.turn_on o t → (M_sounding e) t := fun t h => h.2
    exact fun hP => he ▸ «tri:turn_on» e eff hs (hc (hpre _ hP))
  · -- pause:  chosen -> paused
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.pause o t → («pause/P» e) t := fun t h => h.2
    exact fun hP => he ▸ «tri:pause» e eff hs (hc (hpre _ hP))
  · -- turn_off:  chosen -> silenced
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.turn_off o t → («turn_off/P» e) t := fun t h => h.2
    exact fun hP => he ▸ «tri:turn_off» e eff hs (hc (hpre _ hP))
  · -- pause_ends:  paused -> sounding
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.pause_ends o t → («go.1/W» e) t := fun t h => («pause_ends.1.1» _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:pause_ends» e eff hs (hc (hpre _ hP))
  · -- stop_paused:  paused -> sounding
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.stop_paused o t → («stop_paused.1/Q» e) t := fun t h => («stop_paused.1.1» _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:stop_paused» e eff hs (hc (hpre _ hP))
  · -- stop_silenced:  silenced -> sounding
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.stop_silenced o t → («stop_paused.1/Q» e) t := fun t h => («stop_silenced.1.1» _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:stop_silenced» e eff hs (hc (hpre _ hP))
  · -- network_lost_paused:  paused -> lost_paused
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.network_lost_paused o t → («network_lost_paused.1/Q» e) t := fun t h => («network_lost_paused.1.1» _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:network_lost_paused» e eff hs (hc (hpre _ hP))
  · -- reactivate_paused:  lost_paused -> sounding
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.reactivate_paused o t → («reactivate_paused/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:reactivate_paused» e eff hs (hc (hpre _ hP))
  · -- keep_paused:  lost_paused -> paused
    exact triple_no_effect hp (fun t h => (keep_paused _ _ _ _ (e.assume t) h))
  · -- network_lost_silenced:  silenced -> lost_silenced
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.network_lost_silenced o t → («network_lost_silenced.1/Q» e) t := fun t h => («network_lost_silenced.1.1» _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:network_lost_silenced» e eff hs (hc (hpre _ hP))
  · -- reactivate_silenced:  lost_silenced -> sounding
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.reactivate_silenced o t → («reactivate_silenced/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:reactivate_silenced» e eff hs (hc (hpre _ hP))
  · -- keep_silenced:  lost_silenced -> silenced
    exact triple_no_effect hp (fun t h => (keep_silenced _ _ _ _ (e.assume t) h))

open ASG_2.Alarm_Signal_Thread.i in
/-- Alarm_Signal_Thread.i's verification conditions hold. -/
theorem vcs (e : Env) : VCs (machine e) where
  transition τ o a hp := vc_transition e τ o a hp
  invariant s hs t hM := by
    cases s
    · exact hs.elim
    · trivial
    · exact hs.elim
    · trivial
    · trivial
    · exact hs.elim
    · exact hs.elim
  serban s hs t hM := by
    cases s
    · exact ⟨.go, rfl, fun _ => trivial⟩
    · exact hs.elim
    · have h : («chosen/serban» e) t := (chosen_serban _ _ _ _ (e.assume t))
      rcases h with h | h | h
      · exact ⟨.turn_on, rfl, fun _ => h⟩
      · exact ⟨.pause, rfl, fun _ => h⟩
      · exact ⟨.turn_off, rfl, fun _ => h⟩
    · exact hs.elim
    · exact hs.elim
    · have h : («lost_paused/serban» e) t := (lost_paused_serban _ _ _ _ (e.assume t) hM)
      rcases h with h | h
      · exact ⟨.reactivate_paused, rfl, fun _ => h⟩
      · exact ⟨.keep_paused, rfl, fun _ => h⟩
    · have h : («lost_paused/serban» e) t := (lost_silenced_serban _ _ _ _ (e.assume t) hM)
      rcases h with h | h
      · exact ⟨.reactivate_silenced, rfl, fun _ => h⟩
      · exact ⟨.keep_silenced, rfl, fun _ => h⟩

/-- **Alarm_Signal_Thread.i is correct.**  Every run of its state machine (`PO.Run`) that starts in `powerOn`
with its assertion true is correct (`PO.Correct`). -/
theorem ASG_correct (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0))) :
    Correct (machine e) r :=
  machine_correct _ (vcs e) r fun h0 => by
    obtain ⟨hs, ha⟩ := hinit h0
    show assertion e (r.state 0) _
    rw [hs]
    exact ha

/-! ## Its sends

Whenever a transition is taken in a run as above, each send in its effect (by succession and
fork) is performed:  via an event port, its event, with the port's guaranty, if it has one,
true when it starts;  via a data port, with the port's guaranties and value true when it
starts.  What a receiver connected to the port may assume (`PO.Composite`).
-/

open ASG_2.Alarm_Signal_Thread.i in
/-- Whenever `go` is taken, its send `go.3` via `alarm_signals` is performed, (`alarm_signals` has no guaranty). -/
theorem «sends:go.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.go) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (ASG_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.go (r.stateOcc i) t → (fun _ => True) t := fun t h => h.2
  exact «out:go.3@go» e eff hs (hc (hpre _ hP))

open ASG_2.Alarm_Signal_Thread.i in
/-- Whenever `turn_on` is taken, its send `turn_on.2` via `alarm_signals` is performed, (`alarm_signals` has no guaranty). -/
theorem «sends:turn_on.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.turn_on) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (ASG_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.turn_on (r.stateOcc i) t → (M_sounding e) t := fun t h => h.2
  exact «out:turn_on.2@turn_on» e eff hs (hc (hpre _ hP))

open ASG_2.Alarm_Signal_Thread.i in
/-- Whenever `pause` is taken, its send `pause.3` via `alarm_signals` is performed, (`alarm_signals` has no guaranty). -/
theorem «sends:pause.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.pause) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (ASG_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.pause (r.stateOcc i) t → («pause/P» e) t := fun t h => h.2
  exact «out:pause.3@pause» e eff hs (hc (hpre _ hP))

open ASG_2.Alarm_Signal_Thread.i in
/-- Whenever `turn_off` is taken, its send `turn_off.3` via `alarm_signals` is performed, (`alarm_signals` has no guaranty). -/
theorem «sends:turn_off.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.turn_off) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (ASG_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.turn_off (r.stateOcc i) t → («turn_off/P» e) t := fun t h => h.2
  exact «out:turn_off.3@turn_off» e eff hs (hc (hpre _ hP))

open ASG_2.Alarm_Signal_Thread.i in
/-- Whenever `pause_ends` is taken, its send `pause_ends.3` via `alarm_signals` is performed, (`alarm_signals` has no guaranty). -/
theorem «sends:pause_ends.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.pause_ends) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (ASG_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.pause_ends (r.stateOcc i) t → («go.1/W» e) t := fun t h => («pause_ends.1.1» _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:pause_ends.3@pause_ends» e eff hs (hc (hpre _ hP))

open ASG_2.Alarm_Signal_Thread.i in
/-- Whenever `stop_paused` is taken, its send `stop_paused.4` via `alarm_signals` is performed, (`alarm_signals` has no guaranty). -/
theorem «sends:stop_paused.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_paused) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (ASG_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_paused (r.stateOcc i) t → («stop_paused.1/Q» e) t := fun t h => («stop_paused.1.1» _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:stop_paused.4@stop_paused» e eff hs (hc (hpre _ hP))

open ASG_2.Alarm_Signal_Thread.i in
/-- Whenever `stop_silenced` is taken, its send `stop_silenced.4` via `alarm_signals` is performed, (`alarm_signals` has no guaranty). -/
theorem «sends:stop_silenced.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.stop_silenced) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (ASG_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.stop_silenced (r.stateOcc i) t → («stop_paused.1/Q» e) t := fun t h => («stop_silenced.1.1» _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:stop_silenced.4@stop_silenced» e eff hs (hc (hpre _ hP))

open ASG_2.Alarm_Signal_Thread.i in
/-- Whenever `reactivate_paused` is taken, its send `reactivate_paused.3` via `alarm_signals` is performed, (`alarm_signals` has no guaranty). -/
theorem «sends:reactivate_paused.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.reactivate_paused) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (ASG_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.reactivate_paused (r.stateOcc i) t → («reactivate_paused/P» e) t := fun t h => h
  exact «out:reactivate_paused.3@reactivate_paused» e eff hs (hc (hpre _ hP))

open ASG_2.Alarm_Signal_Thread.i in
/-- Whenever `reactivate_silenced` is taken, its send `reactivate_silenced.3` via `alarm_signals` is performed, (`alarm_signals` has no guaranty). -/
theorem «sends:reactivate_silenced.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.reactivate_silenced) :
    ∃ snd : Occurrence, Occurs e.alarm_signals (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (ASG_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.reactivate_silenced (r.stateOcc i) t → («reactivate_silenced/P» e) t := fun t h => h
  exact «out:reactivate_silenced.3@reactivate_silenced» e eff hs (hc (hpre _ hP))

end ASG
