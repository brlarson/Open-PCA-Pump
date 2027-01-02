import PO
import BT_2
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-!
# BT:  Boss_Thread.i is correct

Written by the SFS Proof Assistant's `Correct.py` from `BT_0.po` .. `BT_2.po`, its obligations
proved in `BT_2.lean`:  regenerate it, rather than edit it, when they change.

- `machine`:  Boss_Thread.i's state machine as `PO.Machine` sees it:  43 states, 39 of them complete,
  and 95 transitions;
- `vc_transition`:  each transition's VC from its obligations, each rule of its reduction one of
  `PO`'s or `SFS`'s soundness lemmas, the semantics of each action of its effect what the
  transition's performance does (`performs`);  what its precondition gives is taken at the
  dispatch, where its `NoneSince` holds, and only that is carried into the effect;
- `vcs`:  with each complete state's invariant VC and each Serban's theorem;
- `BT_correct`:  every run of it that starts in `UC1_1_press_power_switch` is correct (`PO.machine_correct`).

Each condition is the term `cond%` elaborates its formula to, read back from Lean, so that
`po_apply` unifies it with the obligations' theorems.
-/

namespace BT

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Boss_Thread.i's features, as its obligations bind them, and its assumptions (VCgen's, every
obligation's `A`), which hold at every instant. -/
structure Env where
  display_message : Occurrence
  check_prescription : Occurrence
  prescription_okay : Occurrence
  begin_priming : Occurrence
  low_reservoir : Occurrence
  empty_reservoir : Occurrence
  PRIME_FAIL : KerML.Root.Element
  iPCA_Assertions : Occurrence
  NEW_EVENT_RECORD : KerML.Root.Element
  itm : KerML.Root.Element
  value : KerML.Root.Element
  log_event : Occurrence
  LONG_PAUSE : KerML.Root.Element
  RxOKAY : KerML.Root.Element
  LOW_RESERVOIR : KerML.Root.Element
  EMPTY_RESERVOIR : KerML.Root.Element
  post_done : Occurrence
  post_fail : Occurrence
  incomingBuffer : KerML.Root.Element
  elements : KerML.Root.Element
  stop_button_pressed : Occurrence
  do_scan : Occurrence
  scan_done : Occurrence
  authentication_fail : Occurrence
  authentication_pass : Occurrence
  authenticate_clinician : Occurrence
  authenticate_patient : Occurrence
  authenticate_prescription : Occurrence
  drug_not_in_library : Occurrence
  hard_limit_violated : Occurrence
  reject_soft_limit_exception : Occurrence
  door_closed : Occurrence
  start_button_pressed : Occurrence
  at_max_drug_per_hour : Occurrence
  pump_at_KVO_rate : Occurrence
  stop_pumping_completely : Occurrence
  flush_button_pressed : Occurrence
  turn_off : Occurrence
  sound_type : Occurrence
  vial_loaded : Occurrence
  what : KerML.Root.Element
  begin_infusion : Occurrence
  end_priming : Occurrence
  priming_failure : Occurrence
  long_pause : Occurrence
  halt_infusion : Occurrence
  begin_flushing : Occurrence
  end_flushing : Occurrence
  assume : ∀ condNow : Time,
    Assert.DSLAnd.conj (TimedOut {begin_priming} (6.0 : ℝ) condNow → Assert.DSLEq.eq (Get
    iPCA_Assertions PRIME_FAIL condNow) trueItem) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    iPCA_Assertions NEW_EVENT_RECORD condNow) (GetIn log_event itm value condNow))
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (TimedOut {display_message} (180.0 : ℝ) condNow)
    (TimedOut {check_prescription} (180.0 : ℝ) condNow) → Assert.DSLEq.eq (Get iPCA_Assertions
    LONG_PAUSE condNow) trueItem) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    prescription_okay) condNow → Assert.DSLEq.eq (Get iPCA_Assertions RxOKAY condNow) trueItem)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond low_reservoir) condNow → Assert.DSLEq.eq
    (Get iPCA_Assertions LOW_RESERVOIR condNow) trueItem) (interpAt (Assert.DSLCond.toCond
    empty_reservoir) condNow → Assert.DSLEq.eq (Get iPCA_Assertions EMPTY_RESERVOIR condNow)
    trueItem)))))

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `M_UC1_10_display_insert_vial`:  << I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def M_UC1_10_display_insert_vial (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem

/-- `EC4`'s condition (its source's occurrence `o`). -/
def X_EC4 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.post_fail) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.post_fail e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.post_fail) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.post_fail
    e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.post_done) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.post_done e.incomingBuffer
    e.elements u)))))

/-- `EC4a`'s condition (its source's occurrence `o`). -/
def X_EC4a (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.post_fail} (2.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o) condNow,
    Assert.DSLNot.neg (TimedOut {e.post_fail} (2.0 : ℝ) u))

/-- `EC4b`'s condition (its source's occurrence `o`). -/
def X_EC4b (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.post_done) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.post_done e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.post_fail) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.post_fail
    e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.post_done) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.post_done e.incomingBuffer
    e.elements u)))))

/-- `UC1_2`'s condition (its source's occurrence `o`). -/
def X_UC1_2 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u))) (TimedOut
    {e.post_done} (10.0 : ℝ) u)))

/-- `EC17`'s condition (its source's occurrence `o`). -/
def X_EC17 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.post_done} (10.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o) condNow,
    Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed
    e.incomingBuffer e.elements u))) (TimedOut {e.post_done} (10.0 : ℝ) u)))

/-- `EC17a_stop_button_pressed`'s condition (its source's occurrence `o`). -/
def X_EC17a_stop_button_pressed (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u))) (TimedOut
    {e.post_done} (15.0 : ℝ) u)))

/-- `EC17a_timeout`'s condition (its source's occurrence `o`). -/
def X_EC17a_timeout (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.post_done} (15.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o) condNow,
    Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed
    e.incomingBuffer e.elements u))) (TimedOut {e.post_done} (15.0 : ℝ) u)))

/-- `UC1_3a`'s condition (its source's occurrence `o`). -/
def X_UC1_3a (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.scan_done) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.scan_done e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.scan_done) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.scan_done
    e.incomingBuffer e.elements u))) (TimedOut {e.do_scan} (60.0 : ℝ) u)))

/-- `UC1_3_rescan`'s condition (its source's occurrence `o`). -/
def X_UC1_3_rescan (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.do_scan} (60.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o) condNow,
    Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.scan_done) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.scan_done e.incomingBuffer
    e.elements u))) (TimedOut {e.do_scan} (60.0 : ℝ) u)))

/-- `UC1_4`'s condition (its source's occurrence `o`). -/
def X_UC1_4 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer e.elements u)))))

/-- `EC14`'s condition (its source's occurrence `o`). -/
def X_EC14 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer e.elements u)))))

/-- `EC14a_stop_button_pressed`'s condition (its source's occurrence `o`). -/
def X_EC14a_stop_button_pressed (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u))) (TimedOut
    {e.authenticate_clinician} (90.0 : ℝ) u)))

/-- `EC14a_timeout`'s condition (its source's occurrence `o`). -/
def X_EC14a_timeout (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.authenticate_clinician} (90.0 : ℝ) condNow) (∀ u ∈ Set.Ico
    (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))) (TimedOut {e.authenticate_clinician}
    (90.0 : ℝ) u)))

/-- `UC1_5`'s condition (its source's occurrence `o`). -/
def X_UC1_5 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.scan_done) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.scan_done e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.scan_done) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.scan_done
    e.incomingBuffer e.elements u))) (TimedOut {e.display_message} (180.0 : ℝ) u)))

/-- `UC1_6`'s condition (its source's occurrence `o`). -/
def X_UC1_6 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer e.elements u)))))

/-- `EC15`'s condition (its source's occurrence `o`). -/
def X_EC15 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer e.elements u)))))

/-- `EC15a_stop_button_pressed`'s condition (its source's occurrence `o`). -/
def X_EC15a_stop_button_pressed (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u))) (TimedOut
    {e.authenticate_patient} (90.0 : ℝ) u)))

/-- `EC15a_timeout`'s condition (its source's occurrence `o`). -/
def X_EC15a_timeout (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.authenticate_patient} (90.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth
    o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))) (TimedOut {e.authenticate_patient}
    (90.0 : ℝ) u)))

/-- `UC1_7`'s condition (its source's occurrence `o`). -/
def X_UC1_7 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.scan_done) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.scan_done e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.scan_done) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.scan_done
    e.incomingBuffer e.elements u))) (TimedOut {e.display_message} (180.0 : ℝ) u)))

/-- `UC1_8`'s condition (its source's occurrence `o`). -/
def X_UC1_8 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer e.elements u)))))

/-- `EC16`'s condition (its source's occurrence `o`). -/
def X_EC16 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer e.elements u)))))

/-- `EC16a_stop_button_pressed`'s condition (its source's occurrence `o`). -/
def X_EC16a_stop_button_pressed (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u))) (TimedOut
    {e.authenticate_prescription} (90.0 : ℝ) u)))

/-- `EC16a_timeout`'s condition (its source's occurrence `o`). -/
def X_EC16a_timeout (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.authenticate_prescription} (90.0 : ℝ) condNow) (∀ u ∈ Set.Ico
    (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))) (TimedOut {e.authenticate_prescription}
    (90.0 : ℝ) u)))

/-- `UC1_9a`'s condition (its source's occurrence `o`). -/
def X_UC1_9a (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violated)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violated e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.reject_soft_limit_exception) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.reject_soft_limit_exception e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.prescription_okay) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.prescription_okay e.incomingBuffer e.elements u))) (TimedOut
    {e.check_prescription} (180.0 : ℝ) u))))))

/-- `UC1_9b_stop_button_pressed`'s condition (its source's occurrence `o`). -/
def X_UC1_9b_stop_button_pressed (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u))) (TimedOut
    {e.check_prescription} (90.0 : ℝ) u)))

/-- `UC1_9b_timeout`'s condition (its source's occurrence `o`). -/
def X_UC1_9b_timeout (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.check_prescription} (90.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))) (TimedOut {e.check_prescription}
    (90.0 : ℝ) u)))

/-- `EC3`'s condition (its source's occurrence `o`). -/
def X_EC3 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violated)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violated e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violated)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violated e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.reject_soft_limit_exception) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.reject_soft_limit_exception e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.prescription_okay) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.prescription_okay e.incomingBuffer e.elements u))) (TimedOut
    {e.check_prescription} (180.0 : ℝ) u))))))

/-- `EC3a_stop_button_pressed`'s condition (its source's occurrence `o`). -/
def X_EC3a_stop_button_pressed (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u))) (TimedOut
    {e.hard_limit_violated} (90.0 : ℝ) u)))

/-- `EC3a_timeout`'s condition (its source's occurrence `o`). -/
def X_EC3a_timeout (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.hard_limit_violated} (90.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth
    o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))) (TimedOut {e.hard_limit_violated}
    (90.0 : ℝ) u)))

/-- `EC2`'s condition (its source's occurrence `o`). -/
def X_EC2 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.reject_soft_limit_exception) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.reject_soft_limit_exception e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.drug_not_in_library e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hard_limit_violated) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.hard_limit_violated e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.reject_soft_limit_exception) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.reject_soft_limit_exception e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.prescription_okay) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.prescription_okay e.incomingBuffer e.elements u)))
    (TimedOut {e.check_prescription} (180.0 : ℝ) u))))))

/-- `EC2a_stop_button_pressed`'s condition (its source's occurrence `o`). -/
def X_EC2a_stop_button_pressed (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u))) (TimedOut
    {e.reject_soft_limit_exception} (90.0 : ℝ) u)))

/-- `EC2a_timeout`'s condition (its source's occurrence `o`). -/
def X_EC2a_timeout (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.reject_soft_limit_exception} (90.0 : ℝ) condNow) (∀ u ∈ Set.Ico
    (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))) (TimedOut {e.reject_soft_limit_exception}
    (90.0 : ℝ) u)))

/-- `UC1_9c`'s condition (its source's occurrence `o`). -/
def X_UC1_9c (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.prescription_okay)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.prescription_okay e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.hard_limit_violated)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.hard_limit_violated e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.reject_soft_limit_exception) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.reject_soft_limit_exception e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.prescription_okay) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.prescription_okay e.incomingBuffer e.elements u))) (TimedOut
    {e.check_prescription} (180.0 : ℝ) u))))))

/-- `UC1_10`'s condition (its source's occurrence `o`). -/
def X_UC1_10 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_closed) condNow)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.door_closed e.incomingBuffer e.elements condNow)))
    (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.door_closed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.door_closed e.incomingBuffer e.elements u))) (TimedOut {e.display_message} (180.0 : ℝ) u)))

/-- `UC1_11`'s condition (its source's occurrence `o`). -/
def X_UC1_11 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.door_closed} (20.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (TimedOut {e.door_closed} (20.0 : ℝ) u))

/-- `UC1_12`'s condition (its source's occurrence `o`). -/
def X_UC1_12 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements u))) (TimedOut
    {e.display_message} (180.0 : ℝ) u)))

/-- `UC1_13`'s condition (its source's occurrence `o`). -/
def X_UC1_13 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u))) (TimedOut
    {e.begin_priming} (6.0 : ℝ) u)))

/-- `EC6`'s condition (its source's occurrence `o`). -/
def X_EC6 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.begin_priming} (6.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))) (TimedOut {e.begin_priming} (6.0 : ℝ)
    u)))

/-- `EC6a_stop_button_pressed`'s condition (its source's occurrence `o`). -/
def X_EC6a_stop_button_pressed (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u))) (TimedOut
    {e.begin_priming} (90.0 : ℝ) u)))

/-- `EC6a_timeout`'s condition (its source's occurrence `o`). -/
def X_EC6a_timeout (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.begin_priming} (90.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))) (TimedOut {e.begin_priming} (90.0 : ℝ)
    u)))

/-- `UC1_15`'s condition (its source's occurrence `o`). -/
def X_UC1_15 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements u))) (TimedOut
    {e.display_message} (180.0 : ℝ) u)))

/-- `EC24_wristband_pause`'s condition (its source's occurrence `o`). -/
def X_EC24_wristband_pause (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.display_message} (180.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.scan_done) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.scan_done
    e.incomingBuffer e.elements u))) (TimedOut {e.display_message} (180.0 : ℝ) u)))

/-- `EC24_wristband_resume`'s condition (its source's occurrence `o`). -/
def X_EC24_wristband_resume (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.scan_done) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.scan_done e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer e.elements u))))))

/-- `EC24_wristband_scan`'s condition (its source's occurrence `o`). -/
def X_EC24_wristband_scan (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.scan_done) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.scan_done e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.authentication_pass e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.scan_done) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.scan_done e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.authentication_fail) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.authentication_fail e.incomingBuffer e.elements u))))))

/-- `EC24_wristband_fail`'s condition (its source's occurrence `o`). -/
def X_EC24_wristband_fail (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.scan_done) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.scan_done e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer e.elements u))))))

/-- `EC24_label_pause`'s condition (its source's occurrence `o`). -/
def X_EC24_label_pause (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.display_message} (180.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.scan_done) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.scan_done
    e.incomingBuffer e.elements u))) (TimedOut {e.display_message} (180.0 : ℝ) u)))

/-- `EC24_label_resume`'s condition (its source's occurrence `o`). -/
def X_EC24_label_resume (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.scan_done) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.scan_done e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer e.elements u))))))

/-- `EC24_label_scan`'s condition (its source's occurrence `o`). -/
def X_EC24_label_scan (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.scan_done) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.scan_done e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.authentication_pass e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.scan_done) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.scan_done e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.authentication_fail) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.authentication_fail e.incomingBuffer e.elements u))))))

/-- `EC24_label_fail`'s condition (its source's occurrence `o`). -/
def X_EC24_label_fail (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.scan_done) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.scan_done e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer e.elements u))))))

/-- `EC24_check_pause`'s condition (its source's occurrence `o`). -/
def X_EC24_check_pause (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.check_prescription} (180.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth
    o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.drug_not_in_library e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.hard_limit_violated) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.hard_limit_violated e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.reject_soft_limit_exception) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.reject_soft_limit_exception e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.prescription_okay) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.prescription_okay e.incomingBuffer e.elements u)))
    (TimedOut {e.check_prescription} (180.0 : ℝ) u))))))

/-- `EC24_check_resume`'s condition (its source's occurrence `o`). -/
def X_EC24_check_resume (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.prescription_okay) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.prescription_okay e.incomingBuffer e.elements u)))))

/-- `EC24_vial_pause`'s condition (its source's occurrence `o`). -/
def X_EC24_vial_pause (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.display_message} (180.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.door_closed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.door_closed
    e.incomingBuffer e.elements u))) (TimedOut {e.display_message} (180.0 : ℝ) u)))

/-- `EC24_vial_resume`'s condition (its source's occurrence `o`). -/
def X_EC24_vial_resume (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_closed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.door_closed e.incomingBuffer e.elements u)))))

/-- `EC24_vial_door`'s condition (its source's occurrence `o`). -/
def X_EC24_vial_door (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_closed) condNow)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.door_closed e.incomingBuffer e.elements condNow)))
    (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.authentication_pass e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.door_closed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.door_closed
    e.incomingBuffer e.elements u)))))

/-- `EC24_prime_pause`'s condition (its source's occurrence `o`). -/
def X_EC24_prime_pause (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.display_message} (180.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.start_button_pressed e.incomingBuffer e.elements u))) (TimedOut {e.display_message}
    (180.0 : ℝ) u)))

/-- `EC24_prime_resume`'s condition (its source's occurrence `o`). -/
def X_EC24_prime_resume (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements u)))))

/-- `EC24_prime_start`'s condition (its source's occurrence `o`). -/
def X_EC24_prime_start (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements u)))))

/-- `EC24_needle_pause`'s condition (its source's occurrence `o`). -/
def X_EC24_needle_pause (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.display_message} (180.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.start_button_pressed e.incomingBuffer e.elements u))) (TimedOut {e.display_message}
    (180.0 : ℝ) u)))

/-- `EC24_needle_resume`'s condition (its source's occurrence `o`). -/
def X_EC24_needle_resume (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements u)))))

/-- `EC24_needle_start`'s condition (its source's occurrence `o`). -/
def X_EC24_needle_start (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements u)))))

/-- `EC24_check_okay`'s condition (its source's occurrence `o`). -/
def X_EC24_check_okay (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.prescription_okay)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.prescription_okay e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.prescription_okay) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.prescription_okay e.incomingBuffer e.elements u)))))

/-- `UC1_16`'s condition (its source's occurrence `o`). -/
def X_UC1_16 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.at_max_drug_per_hour e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements
    u))))))))))

/-- `UC7`'s condition (its source's occurrence `o`). -/
def X_UC7 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.at_max_drug_per_hour e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))))))))

/-- `UC5`'s condition (its source's occurrence `o`). -/
def X_UC5 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.at_max_drug_per_hour e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements
    u))))))))))

/-- `EC20`'s condition (its source's occurrence `o`). -/
def X_EC20 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.at_max_drug_per_hour e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements
    u))))))))))

/-- `EC21`'s condition (its source's occurrence `o`). -/
def X_EC21 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.at_max_drug_per_hour e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements
    u))))))))))

/-- `EC13`'s condition (its source's occurrence `o`). -/
def X_EC13 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.at_max_drug_per_hour e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.at_max_drug_per_hour e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements
    u))))))))))

/-- `EC13_stop`'s condition (its source's occurrence `o`). -/
def X_EC13_stop (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements
    u))))))))

/-- `EC13_start`'s condition (its source's occurrence `o`). -/
def X_EC13_start (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements
    u))))))))

/-- `EC13_low`'s condition (its source's occurrence `o`). -/
def X_EC13_low (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements
    u))))))))

/-- `EC13_empty`'s condition (its source's occurrence `o`). -/
def X_EC13_empty (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements
    u))))))))

/-- `EC13_after_stop`'s condition (its source's occurrence `o`). -/
def X_EC13_after_stop (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.at_max_drug_per_hour e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.at_max_drug_per_hour e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))))))))

/-- `EC13_halt`'s condition (its source's occurrence `o`). -/
def X_EC13_halt (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.start_button_pressed e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements
    u))))))))

/-- `EC20_stop`'s condition (its source's occurrence `o`). -/
def X_EC20_stop (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements u)))))))

/-- `EC20_start`'s condition (its source's occurrence `o`). -/
def X_EC20_start (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements u)))))))

/-- `EC20_empty`'s condition (its source's occurrence `o`). -/
def X_EC20_empty (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements u)))))))

/-- `EC20_halt`'s condition (its source's occurrence `o`). -/
def X_EC20_halt (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.start_button_pressed e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements u)))))))

/-- `KVO`'s condition (its source's occurrence `o`). -/
def X_KVO (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.at_max_drug_per_hour e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements
    u))))))))))

/-- `KVO_stop`'s condition (its source's occurrence `o`). -/
def X_KVO_stop (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements
    u))))))))

/-- `KVO_start`'s condition (its source's occurrence `o`). -/
def X_KVO_start (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements
    u))))))))

/-- `KVO_low`'s condition (its source's occurrence `o`). -/
def X_KVO_low (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements
    u))))))))

/-- `KVO_empty`'s condition (its source's occurrence `o`). -/
def X_KVO_empty (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir) u) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements
    u))))))))

/-- `KVO_halt`'s condition (its source's occurrence `o`). -/
def X_KVO_halt (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.start_button_pressed e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements
    u))))))))

/-- `KVO_after_stop`'s condition (its source's occurrence `o`). -/
def X_KVO_after_stop (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.at_max_drug_per_hour e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))))))))

/-- `Halt`'s condition (its source's occurrence `o`). -/
def X_Halt (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.start_button_pressed e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.low_reservoir) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.low_reservoir e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.empty_reservoir) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.empty_reservoir e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.at_max_drug_per_hour e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.stop_pumping_completely e.incomingBuffer e.elements
    u))))))))))

/-- `Halt_after_stop`'s condition (its source's occurrence `o`). -/
def X_Halt_after_stop (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.start_button_pressed e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.at_max_drug_per_hour e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))))))))

/-- `UC1_17a`'s condition (its source's occurrence `o`). -/
def X_UC1_17a (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.at_max_drug_per_hour e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.pump_at_KVO_rate e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_pumping_completely) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_pumping_completely e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.stop_button_pressed e.incomingBuffer e.elements u))))))))

/-- `UC1_18`'s condition (its source's occurrence `o`). -/
def X_UC1_18 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.stop_button_pressed e.incomingBuffer e.elements u))))

/-- `UC8_4`'s condition (its source's occurrence `o`). -/
def X_UC8_4 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.flush_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.flush_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.flush_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.flush_button_pressed e.incomingBuffer e.elements u))))

/-- `UC8_5`'s condition (its source's occurrence `o`). -/
def X_UC8_5 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.stop_button_pressed e.incomingBuffer e.elements u))))

/-- `UC1_19`'s condition (its source's occurrence `o`). -/
def X_UC1_19 (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.stop_button_pressed e.incomingBuffer e.elements u))))

/-- `UC1_19a`'s condition (its source's occurrence `o`). -/
def X_UC1_19a (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.turn_off) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.turn_off e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.turn_off) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.turn_off
    e.incomingBuffer e.elements u))))

/-- `UC1_1.1/Q`:  << I[[display_message::itm::value,now]] = Message::No_Message >> -/
def «UC1_1.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "No_Message")

/-- `UC1_1.1/W`:  << (Message::No_Message) = Message::No_Message >> -/
def «UC1_1.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "No_Message") (enumItem "Message" "No_Message")

/-- `UC1_1.3/Q`:  << I[[sound_type::itm::value,now]] = PcaSound::Silence >> -/
def «UC1_1.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.sound_type e.itm e.value condNow) (enumItem "PcaSound" "Silence")

/-- `UC1_1.3/W`:  << (PcaSound::Silence) = PcaSound::Silence >> -/
def «UC1_1.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "PcaSound" "Silence") (enumItem "PcaSound" "Silence")

/-- `UC1_1.5/Q`:  << I[[vial_loaded::itm::value,now]] = false >> -/
def «UC1_1.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.vial_loaded e.itm e.value condNow) falseItem

/-- `UC1_1.5/W`:  << false = false >> -/
def «UC1_1.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq falseItem falseItem

/-- `UC1_1.7/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Power_On >> -/
def «UC1_1.7/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Power_On")

/-- `UC1_1.7/W`:  << (LoggedEvent::Power_On) = LoggedEvent::Power_On >> -/
def «UC1_1.7/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Power_On") (enumItem "LoggedEvent" "Power_On")

/-- `EC4.1/Q`:  << post_fail@now >> -/
def «EC4.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.post_fail) condNow

/-- `EC4.2/Q`:  << I[[display_message::itm::value,now]] = Message::POST_failure >> -/
def «EC4.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "POST_failure")

/-- `EC4.2/W`:  << (Message::POST_failure) = Message::POST_failure >> -/
def «EC4.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "POST_failure") (enumItem "Message" "POST_failure")

/-- `EC4.4/Q`:  << I[[sound_type::itm::value,now]] = PcaSound::Beep >> -/
def «EC4.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.sound_type e.itm e.value condNow) (enumItem "PcaSound" "Beep")

/-- `EC4.4/W`:  << (PcaSound::Beep) = PcaSound::Beep >> -/
def «EC4.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "PcaSound" "Beep") (enumItem "PcaSound" "Beep")

/-- `EC4.6/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Failed >> -/
def «EC4.6/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "POST_Failed")

/-- `EC4.6/W`:  << (LoggedEvent::POST_Failed) = LoggedEvent::POST_Failed >> -/
def «EC4.6/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "POST_Failed") (enumItem "LoggedEvent" "POST_Failed")

/-- `EC4a.3/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >> -/
def «EC4a.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Failure_Timed_Out")

/-- `EC4a.3/W`:  << (LoggedEvent::Failure_Timed_Out) = LoggedEvent::Failure_Timed_Out >> -/
def «EC4a.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Failure_Timed_Out") (enumItem "LoggedEvent"
    "Failure_Timed_Out")

/-- `EC4b.1/Q`:  << post_done@now >> -/
def «EC4b.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.post_done) condNow

/-- `EC4b.2/Q`:  << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >> -/
def «EC4b.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "If_Beep_Press_Stop_Button")

/-- `EC4b.2/W`:  << (Message::If_Beep_Press_Stop_Button) = Message::If_Beep_Press_Stop_Button >> -/
def «EC4b.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "If_Beep_Press_Stop_Button") (enumItem "Message"
    "If_Beep_Press_Stop_Button")

/-- `EC4b.6/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Passed >> -/
def «EC4b.6/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "POST_Passed")

/-- `EC4b.6/W`:  << (LoggedEvent::POST_Passed) = LoggedEvent::POST_Passed >> -/
def «EC4b.6/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "POST_Passed") (enumItem "LoggedEvent" "POST_Passed")

/-- `UC1_2.1/Q`:  << stop_button_pressed@now >> -/
def «UC1_2.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.stop_button_pressed) condNow

/-- `UC1_2.2/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Confirmed >> -/
def «UC1_2.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Audio_Confirmed")

/-- `UC1_2.2/W`:  << (LoggedEvent::Audio_Confirmed) = LoggedEvent::Audio_Confirmed >> -/
def «UC1_2.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Audio_Confirmed") (enumItem "LoggedEvent"
    "Audio_Confirmed")

/-- `EC17.1/W`:  << (Message::Sound_Failure) = Message::Sound_Failure >> -/
def «EC17.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Sound_Failure") (enumItem "Message" "Sound_Failure")

/-- `EC17.1/Q`:  << I[[display_message::itm::value,now]] = Message::Sound_Failure >> -/
def «EC17.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "Sound_Failure")

/-- `EC17.5/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Not_Confirmed >> -/
def «EC17.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Audio_Not_Confirmed")

/-- `EC17.5/W`:  << (LoggedEvent::Audio_Not_Confirmed) = LoggedEvent::Audio_Not_Confirmed >> -/
def «EC17.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Audio_Not_Confirmed") (enumItem "LoggedEvent"
    "Audio_Not_Confirmed")

/-- `EC17a_stop_button_pressed.2/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >> -/
def «EC17a_stop_button_pressed.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Failure_Acknowledged")

/-- `EC17a_stop_button_pressed.2/W`:  << (LoggedEvent::Failure_Acknowledged) = LoggedEvent::Failure_Acknowledged >> -/
def «EC17a_stop_button_pressed.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Failure_Acknowledged") (enumItem "LoggedEvent"
    "Failure_Acknowledged")

/-- `UC1_3.1/Q`:  << I[[display_message::itm::value,now]] = Message::Scan_Badge >> -/
def «UC1_3.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "Scan_Badge")

/-- `UC1_3.1/W`:  << (Message::Scan_Badge) = Message::Scan_Badge >> -/
def «UC1_3.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Scan_Badge") (enumItem "Message" "Scan_Badge")

/-- `UC1_3a.1/Q`:  << scan_done@now >> -/
def «UC1_3a.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.scan_done) condNow

/-- `UC1_3a.3/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Badge_Scanned >> -/
def «UC1_3a.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Badge_Scanned")

/-- `UC1_3a.3/W`:  << (LoggedEvent::Badge_Scanned) = LoggedEvent::Badge_Scanned >> -/
def «UC1_3a.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Badge_Scanned") (enumItem "LoggedEvent"
    "Badge_Scanned")

/-- `UC1_3_rescan.1/W`:  << (Message::Scan_Badge_Or_Check_Scanner) = Message::Scan_Badge_Or_Check_Scanner >> -/
def «UC1_3_rescan.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Scan_Badge_Or_Check_Scanner") (enumItem "Message"
    "Scan_Badge_Or_Check_Scanner")

/-- `UC1_3_rescan.1/Q`:  << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >> -/
def «UC1_3_rescan.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "Scan_Badge_Or_Check_Scanner")

/-- `UC1_4.1/Q`:  << authentication_pass@now >> -/
def «UC1_4.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.authentication_pass) condNow

/-- `UC1_4.2/Q`:  << I[[display_message::itm::value,now]] = Message::Scan_Wristband >> -/
def «UC1_4.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "Scan_Wristband")

/-- `UC1_4.2/W`:  << (Message::Scan_Wristband) = Message::Scan_Wristband >> -/
def «UC1_4.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Scan_Wristband") (enumItem "Message" "Scan_Wristband")

/-- `UC1_4.5/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Authenticated >> -/
def «UC1_4.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Clinician_Authenticated")

/-- `UC1_4.5/W`:  << (LoggedEvent::Clinician_Authenticated) = LoggedEvent::Clinician_Authenticated >> -/
def «UC1_4.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Clinician_Authenticated") (enumItem "LoggedEvent"
    "Clinician_Authenticated")

/-- `EC14.1/Q`:  << authentication_fail@now >> -/
def «EC14.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.authentication_fail) condNow

/-- `EC14.2/Q`:  << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >> -/
def «EC14.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "Clinician_Not_Authenticated")

/-- `EC14.2/W`:  << (Message::Clinician_Not_Authenticated) = Message::Clinician_Not_Authenticated >> -/
def «EC14.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Clinician_Not_Authenticated") (enumItem "Message"
    "Clinician_Not_Authenticated")

/-- `EC14.4/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Not_Authenticated >> -/
def «EC14.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Clinician_Not_Authenticated")

/-- `EC14.4/W`:  << (LoggedEvent::Clinician_Not_Authenticated) = LoggedEvent::Clinician_Not_Authenticated >> -/
def «EC14.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Clinician_Not_Authenticated") (enumItem "LoggedEvent"
    "Clinician_Not_Authenticated")

/-- `UC1_5.3/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Wristband_Scanned >> -/
def «UC1_5.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Wristband_Scanned")

/-- `UC1_5.3/W`:  << (LoggedEvent::Wristband_Scanned) = LoggedEvent::Wristband_Scanned >> -/
def «UC1_5.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Wristband_Scanned") (enumItem "LoggedEvent"
    "Wristband_Scanned")

/-- `UC1_6.2/Q`:  << I[[display_message::itm::value,now]] = Message::Scan_Rx >> -/
def «UC1_6.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message" "Scan_Rx")

/-- `UC1_6.2/W`:  << (Message::Scan_Rx) = Message::Scan_Rx >> -/
def «UC1_6.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Scan_Rx") (enumItem "Message" "Scan_Rx")

/-- `UC1_6.5/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Authenticated >> -/
def «UC1_6.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Patient_Authenticated")

/-- `UC1_6.5/W`:  << (LoggedEvent::Patient_Authenticated) = LoggedEvent::Patient_Authenticated >> -/
def «UC1_6.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Patient_Authenticated") (enumItem "LoggedEvent"
    "Patient_Authenticated")

/-- `EC15.2/Q`:  << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >> -/
def «EC15.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "Patient_Not_Authenticated")

/-- `EC15.2/W`:  << (Message::Patient_Not_Authenticated) = Message::Patient_Not_Authenticated >> -/
def «EC15.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Patient_Not_Authenticated") (enumItem "Message"
    "Patient_Not_Authenticated")

/-- `EC15.4/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Not_Authenticated >> -/
def «EC15.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Patient_Not_Authenticated")

/-- `EC15.4/W`:  << (LoggedEvent::Patient_Not_Authenticated) = LoggedEvent::Patient_Not_Authenticated >> -/
def «EC15.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Patient_Not_Authenticated") (enumItem "LoggedEvent"
    "Patient_Not_Authenticated")

/-- `UC1_7.3/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Scanned >> -/
def «UC1_7.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Prescription_Scanned")

/-- `UC1_7.3/W`:  << (LoggedEvent::Prescription_Scanned) = LoggedEvent::Prescription_Scanned >> -/
def «UC1_7.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Prescription_Scanned") (enumItem "LoggedEvent"
    "Prescription_Scanned")

/-- `UC1_8.3/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Authenticated >> -/
def «UC1_8.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Prescription_Authenticated")

/-- `UC1_8.3/W`:  << (LoggedEvent::Prescription_Authenticated) = LoggedEvent::Prescription_Authenticated >> -/
def «UC1_8.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Prescription_Authenticated") (enumItem "LoggedEvent"
    "Prescription_Authenticated")

/-- `EC16.2/Q`:  << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >> -/
def «EC16.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "Prescription_Not_Authenticated")

/-- `EC16.2/W`:  << (Message::Prescription_Not_Authenticated) = Message::Prescription_Not_Authenticated >> -/
def «EC16.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Prescription_Not_Authenticated") (enumItem "Message"
    "Prescription_Not_Authenticated")

/-- `EC16.4/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Not_Authenticated >> -/
def «EC16.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Prescription_Not_Authenticated")

/-- `EC16.4/W`:  << (LoggedEvent::Prescription_Not_Authenticated) = LoggedEvent::Prescription_Not_Authenticated >> -/
def «EC16.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Prescription_Not_Authenticated") (enumItem
    "LoggedEvent" "Prescription_Not_Authenticated")

/-- `UC1_9a.1/Q`:  << drug_not_in_library@now >> -/
def «UC1_9a.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.drug_not_in_library) condNow

/-- `UC1_9a.2/Q`:  << I[[display_message::itm::value,now]] = Message::drug_not_in_library >> -/
def «UC1_9a.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "drug_not_in_library")

/-- `UC1_9a.2/W`:  << (Message::drug_not_in_library) = Message::drug_not_in_library >> -/
def «UC1_9a.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "drug_not_in_library") (enumItem "Message"
    "drug_not_in_library")

/-- `UC1_9a.4/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Drug_Not_In_Library >> -/
def «UC1_9a.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Drug_Not_In_Library")

/-- `UC1_9a.4/W`:  << (LoggedEvent::Drug_Not_In_Library) = LoggedEvent::Drug_Not_In_Library >> -/
def «UC1_9a.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Drug_Not_In_Library") (enumItem "LoggedEvent"
    "Drug_Not_In_Library")

/-- `EC3.1/Q`:  << hard_limit_violated@now >> -/
def «EC3.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.hard_limit_violated) condNow

/-- `EC3.2/Q`:  << I[[display_message::itm::value,now]] = Message::hard_limit_violated >> -/
def «EC3.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "hard_limit_violated")

/-- `EC3.2/W`:  << (Message::hard_limit_violated) = Message::hard_limit_violated >> -/
def «EC3.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "hard_limit_violated") (enumItem "Message"
    "hard_limit_violated")

/-- `EC3.4/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Hard_Limit_Violated >> -/
def «EC3.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Hard_Limit_Violated")

/-- `EC3.4/W`:  << (LoggedEvent::Hard_Limit_Violated) = LoggedEvent::Hard_Limit_Violated >> -/
def «EC3.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Hard_Limit_Violated") (enumItem "LoggedEvent"
    "Hard_Limit_Violated")

/-- `EC2.1/Q`:  << reject_soft_limit_exception@now >> -/
def «EC2.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.reject_soft_limit_exception) condNow

/-- `EC2.2/Q`:  << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >> -/
def «EC2.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "Soft_Limit_Rejected")

/-- `EC2.2/W`:  << (Message::Soft_Limit_Rejected) = Message::Soft_Limit_Rejected >> -/
def «EC2.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Soft_Limit_Rejected") (enumItem "Message"
    "Soft_Limit_Rejected")

/-- `EC2.4/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Soft_Limit_Rejected >> -/
def «EC2.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Soft_Limit_Rejected")

/-- `EC2.4/W`:  << (LoggedEvent::Soft_Limit_Rejected) = LoggedEvent::Soft_Limit_Rejected >> -/
def «EC2.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Soft_Limit_Rejected") (enumItem "LoggedEvent"
    "Soft_Limit_Rejected")

/-- `UC1_9c.1/Q`:  << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_9c.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.prescription_okay) condNow)
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `UC1_9c.2/Q`:  << I[[display_message::itm::value,now]] = Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_9c.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem
    "Message" "Insert_Vial_Close_Door_and_Attach_Infusion_Set")) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `UC1_9c.2/W`:  << (Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set) = Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_9c.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "Message"
    "Insert_Vial_Close_Door_and_Attach_Infusion_Set") (enumItem "Message"
    "Insert_Vial_Close_Door_and_Attach_Infusion_Set")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)

/-- `UC1_9c.5/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_9c.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess
    e.log_event e.itm) e.value) e.what).valueAt condNow) (enumItem "LoggedEvent"
    "Prescription_Approved")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `UC1_9c.5/W`:  << (LoggedEvent::Prescription_Approved) = LoggedEvent::Prescription_Approved and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_9c.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LoggedEvent" "Prescription_Approved") (enumItem
    "LoggedEvent" "Prescription_Approved")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY
    condNow) trueItem)

/-- `UC1_10.1/Q`:  << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_10.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.door_closed) condNow) (Assert.DSLEq.eq
    (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `UC1_10.2/Q`:  << I[[display_message::itm::value,now]] = Message::Attach_Tube and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_10.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem
    "Message" "Attach_Tube")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `UC1_10.2/W`:  << (Message::Attach_Tube) = Message::Attach_Tube and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_10.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "Message" "Attach_Tube") (enumItem "Message"
    "Attach_Tube")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `UC1_10.4/Q`:  << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_10.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.vial_loaded e.itm e.value condNow) trueItem)
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `UC1_10.4/W`:  << true = true and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_10.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq trueItem trueItem) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)

/-- `UC1_10.6/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Door_Closed and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_10.6/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess
    e.log_event e.itm) e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Door_Closed"))
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `UC1_10.6/W`:  << (LoggedEvent::Door_Closed) = LoggedEvent::Door_Closed and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_10.6/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LoggedEvent" "Door_Closed") (enumItem
    "LoggedEvent" "Door_Closed")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem)

/-- `UC1_11.1/W`:  << (Message::Press_start_to_begin_priming) = Message::Press_start_to_begin_priming and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_11.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "Message" "Press_start_to_begin_priming")
    (enumItem "Message" "Press_start_to_begin_priming")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)

/-- `UC1_11.1/Q`:  << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_11.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem
    "Message" "Press_start_to_begin_priming")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY
    condNow) trueItem)

/-- `UC1_11.3/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Ready_To_Prime and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_11.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess
    e.log_event e.itm) e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Ready_To_Prime"))
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `UC1_11.3/W`:  << (LoggedEvent::Ready_To_Prime) = LoggedEvent::Ready_To_Prime and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_11.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LoggedEvent" "Ready_To_Prime") (enumItem
    "LoggedEvent" "Ready_To_Prime")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem)

/-- `UC1_12.1/Q`:  << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_12.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed) condNow)
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `UC1_12.2/Q`:  << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_12.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem
    "Message" "Press_stop_to_end_priming")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY
    condNow) trueItem)

/-- `UC1_12.2/W`:  << (Message::Press_stop_to_end_priming) = Message::Press_stop_to_end_priming and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_12.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "Message" "Press_stop_to_end_priming") (enumItem
    "Message" "Press_stop_to_end_priming")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY
    condNow) trueItem)

/-- `UC1_12.5/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Started and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_12.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess
    e.log_event e.itm) e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Priming_Started"))
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `UC1_12.5/W`:  << (LoggedEvent::Priming_Started) = LoggedEvent::Priming_Started and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_12.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LoggedEvent" "Priming_Started") (enumItem
    "LoggedEvent" "Priming_Started")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem)

/-- `UC1_13.1/Q`:  << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_13.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) condNow)
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `UC1_13.2/Q`:  << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_13.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem
    "Message" "Insert_Needle_Then_Press_Start")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY
    condNow) trueItem)

/-- `UC1_13.2/W`:  << (Message::Insert_Needle_Then_Press_Start) = Message::Insert_Needle_Then_Press_Start and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_13.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "Message" "Insert_Needle_Then_Press_Start")
    (enumItem "Message" "Insert_Needle_Then_Press_Start")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)

/-- `UC1_13.5/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Stopped and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_13.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess
    e.log_event e.itm) e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Priming_Stopped"))
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `UC1_13.5/W`:  << (LoggedEvent::Priming_Stopped) = LoggedEvent::Priming_Stopped and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_13.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LoggedEvent" "Priming_Stopped") (enumItem
    "LoggedEvent" "Priming_Stopped")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem)

/-- `EC6.1/W`:  << (Message::Priming_Failure) = Message::Priming_Failure and I[[iPCA_Assertions::PRIME_FAIL,now]] = true >> -/
def «EC6.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "Message" "Priming_Failure") (enumItem "Message"
    "Priming_Failure")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRIME_FAIL condNow) trueItem)

/-- `EC6.1/Q`:  << I[[display_message::itm::value,now]] = Message::Priming_Failure and I[[iPCA_Assertions::PRIME_FAIL,now]] = true >> -/
def «EC6.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem
    "Message" "Priming_Failure")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRIME_FAIL condNow)
    trueItem)

/-- `EC6.5/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Failed >> -/
def «EC6.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Priming_Failed")

/-- `EC6.5/W`:  << (LoggedEvent::Priming_Failed) = LoggedEvent::Priming_Failed >> -/
def «EC6.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Priming_Failed") (enumItem "LoggedEvent"
    "Priming_Failed")

/-- `priming_failure/M`:  << I[[iPCA_Assertions::PRIME_FAIL,now]] = true >> -/
def «priming_failure/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRIME_FAIL condNow) trueItem

/-- `UC1_15.3/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_15.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess
    e.log_event e.itm) e.value) e.what).valueAt condNow) (enumItem "LoggedEvent"
    "Infusion_Started")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `UC1_15.3/W`:  << (LoggedEvent::Infusion_Started) = LoggedEvent::Infusion_Started and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_15.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LoggedEvent" "Infusion_Started") (enumItem
    "LoggedEvent" "Infusion_Started")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem)

/-- `EC24_wristband_pause.1/W`:  << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >> -/
def «EC24_wristband_pause.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LoggedEvent" "Inactivity_Timeout") (enumItem
    "LoggedEvent" "Inactivity_Timeout")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LONG_PAUSE
    condNow) trueItem)

/-- `EC24_wristband_pause.1/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >> -/
def «EC24_wristband_pause.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess
    e.log_event e.itm) e.value) e.what).valueAt condNow) (enumItem "LoggedEvent"
    "Inactivity_Timeout")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LONG_PAUSE condNow) trueItem)

/-- `long_pause/M`:  << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >> -/
def «long_pause/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.LONG_PAUSE condNow) trueItem

/-- `EC24_wristband_resume.5/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >> -/
def «EC24_wristband_resume.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Clinician_Reauthenticated")

/-- `EC24_wristband_resume.5/W`:  << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated >> -/
def «EC24_wristband_resume.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Clinician_Reauthenticated") (enumItem "LoggedEvent"
    "Clinician_Reauthenticated")

/-- `EC24_vial_pause.1/W`:  << (LoggedEvent::Inactivity_Timeout) = LoggedEvent::Inactivity_Timeout and I[[iPCA_Assertions::LONG_PAUSE,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «EC24_vial_pause.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LoggedEvent" "Inactivity_Timeout") (enumItem
    "LoggedEvent" "Inactivity_Timeout")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.LONG_PAUSE condNow) trueItem) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem))

/-- `EC24_vial_pause.1/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout and I[[iPCA_Assertions::LONG_PAUSE,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «EC24_vial_pause.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess
    e.log_event e.itm) e.value) e.what).valueAt condNow) (enumItem "LoggedEvent"
    "Inactivity_Timeout")) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LONG_PAUSE
    condNow) trueItem) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem))

/-- `EC24_vial_pause.2/Q`:  << I[[iPCA_Assertions::LONG_PAUSE,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «EC24_vial_pause.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.LONG_PAUSE condNow) trueItem)
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `EC24_vial_resume.1/Q`:  << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «EC24_vial_resume.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) condNow)
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `EC24_vial_resume.4/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «EC24_vial_resume.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess
    e.log_event e.itm) e.value) e.what).valueAt condNow) (enumItem "LoggedEvent"
    "Clinician_Reauthenticated")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem)

/-- `EC24_vial_resume.4/W`:  << (LoggedEvent::Clinician_Reauthenticated) = LoggedEvent::Clinician_Reauthenticated and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «EC24_vial_resume.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LoggedEvent" "Clinician_Reauthenticated")
    (enumItem "LoggedEvent" "Clinician_Reauthenticated")) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)

/-- `UC1_16.3/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_16.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess
    e.log_event e.itm) e.value) e.what).valueAt condNow) (enumItem "LoggedEvent"
    "Infusion_Stopped")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `UC1_16.3/W`:  << (LoggedEvent::Infusion_Stopped) = LoggedEvent::Infusion_Stopped and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC1_16.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LoggedEvent" "Infusion_Stopped") (enumItem
    "LoggedEvent" "Infusion_Stopped")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem)

/-- `UC7.3/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Resumed and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC7.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess
    e.log_event e.itm) e.value) e.what).valueAt condNow) (enumItem "LoggedEvent"
    "Infusion_Resumed")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `UC7.3/W`:  << (LoggedEvent::Infusion_Resumed) = LoggedEvent::Infusion_Resumed and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC7.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LoggedEvent" "Infusion_Resumed") (enumItem
    "LoggedEvent" "Infusion_Resumed")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem)

/-- `UC5.3/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC5.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess
    e.log_event e.itm) e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Start_Pressed"))
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem)

/-- `UC5.3/W`:  << (LoggedEvent::Start_Pressed) = LoggedEvent::Start_Pressed and I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «UC5.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (enumItem "LoggedEvent" "Start_Pressed") (enumItem
    "LoggedEvent" "Start_Pressed")) (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow)
    trueItem)

/-- `EC20.1/Q`:  << low_reservoir@now >> -/
def «EC20.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.low_reservoir) condNow

/-- `EC20.2/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low >> -/
def «EC20.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Reservoir_Low")

/-- `EC20.2/W`:  << (LoggedEvent::Reservoir_Low) = LoggedEvent::Reservoir_Low >> -/
def «EC20.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Reservoir_Low") (enumItem "LoggedEvent"
    "Reservoir_Low")

/-- `EC21.1/Q`:  << empty_reservoir@now >> -/
def «EC21.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.empty_reservoir) condNow

/-- `EC21.2/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >> -/
def «EC21.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Reservoir_Empty")

/-- `EC21.2/W`:  << (LoggedEvent::Reservoir_Empty) = LoggedEvent::Reservoir_Empty >> -/
def «EC21.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Reservoir_Empty") (enumItem "LoggedEvent"
    "Reservoir_Empty")

/-- `EC13.1/Q`:  << at_max_drug_per_hour@now >> -/
def «EC13.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.at_max_drug_per_hour) condNow

/-- `EC13.2/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Maximum_Dose_Reached >> -/
def «EC13.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Maximum_Dose_Reached")

/-- `EC13.2/W`:  << (LoggedEvent::Maximum_Dose_Reached) = LoggedEvent::Maximum_Dose_Reached >> -/
def «EC13.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Maximum_Dose_Reached") (enumItem "LoggedEvent"
    "Maximum_Dose_Reached")

/-- `EC13_stop.3/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped >> -/
def «EC13_stop.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Infusion_Stopped")

/-- `EC13_stop.3/W`:  << (LoggedEvent::Infusion_Stopped) = LoggedEvent::Infusion_Stopped >> -/
def «EC13_stop.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Infusion_Stopped") (enumItem "LoggedEvent"
    "Infusion_Stopped")

/-- `EC13_start.1/Q`:  << start_button_pressed@now >> -/
def «EC13_start.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.start_button_pressed) condNow

/-- `EC13_start.2/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed >> -/
def «EC13_start.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Start_Pressed")

/-- `EC13_start.2/W`:  << (LoggedEvent::Start_Pressed) = LoggedEvent::Start_Pressed >> -/
def «EC13_start.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Start_Pressed") (enumItem "LoggedEvent"
    "Start_Pressed")

/-- `EC13_halt.1/Q`:  << stop_pumping_completely@now >> -/
def «EC13_halt.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.stop_pumping_completely) condNow

/-- `EC13_halt.2/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Halted_By_Alarm >> -/
def «EC13_halt.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Halted_By_Alarm")

/-- `EC13_halt.2/W`:  << (LoggedEvent::Halted_By_Alarm) = LoggedEvent::Halted_By_Alarm >> -/
def «EC13_halt.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Halted_By_Alarm") (enumItem "LoggedEvent"
    "Halted_By_Alarm")

/-- `KVO.1/Q`:  << pump_at_KVO_rate@now >> -/
def «KVO.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.pump_at_KVO_rate) condNow

/-- `KVO.2/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Held_At_KVO >> -/
def «KVO.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Held_At_KVO")

/-- `KVO.2/W`:  << (LoggedEvent::Held_At_KVO) = LoggedEvent::Held_At_KVO >> -/
def «KVO.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Held_At_KVO") (enumItem "LoggedEvent" "Held_At_KVO")

/-- `UC1_17a.2/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Ended >> -/
def «UC1_17a.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Infusion_Ended")

/-- `UC1_17a.2/W`:  << (LoggedEvent::Infusion_Ended) = LoggedEvent::Infusion_Ended >> -/
def «UC1_17a.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Infusion_Ended") (enumItem "LoggedEvent"
    "Infusion_Ended")

/-- `UC1_17.1/Q`:  << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >> -/
def «UC1_17.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "Remove_Needle_Then_Press_Stop")

/-- `UC1_17.1/W`:  << (Message::Remove_Needle_Then_Press_Stop) = Message::Remove_Needle_Then_Press_Stop >> -/
def «UC1_17.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Remove_Needle_Then_Press_Stop") (enumItem "Message"
    "Remove_Needle_Then_Press_Stop")

/-- `UC1_18.2/Q`:  << I[[display_message::itm::value,now]] = Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >> -/
def «UC1_18.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "Replace_Vial_With_Flushing_Liquid_Then_Press_Flush")

/-- `UC1_18.2/W`:  << (Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush) = Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >> -/
def «UC1_18.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Replace_Vial_With_Flushing_Liquid_Then_Press_Flush")
    (enumItem "Message" "Replace_Vial_With_Flushing_Liquid_Then_Press_Flush")

/-- `UC1_18.6/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Needle_Removed >> -/
def «UC1_18.6/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Needle_Removed")

/-- `UC1_18.6/W`:  << (LoggedEvent::Needle_Removed) = LoggedEvent::Needle_Removed >> -/
def «UC1_18.6/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Needle_Removed") (enumItem "LoggedEvent"
    "Needle_Removed")

/-- `UC8_4.1/Q`:  << flush_button_pressed@now >> -/
def «UC8_4.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.flush_button_pressed) condNow

/-- `UC8_4.2/Q`:  << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >> -/
def «UC8_4.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "Flushing_Press_Stop_To_End")

/-- `UC8_4.2/W`:  << (Message::Flushing_Press_Stop_To_End) = Message::Flushing_Press_Stop_To_End >> -/
def «UC8_4.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Flushing_Press_Stop_To_End") (enumItem "Message"
    "Flushing_Press_Stop_To_End")

/-- `UC8_4.5/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Started >> -/
def «UC8_4.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Flushing_Started")

/-- `UC8_4.5/W`:  << (LoggedEvent::Flushing_Started) = LoggedEvent::Flushing_Started >> -/
def «UC8_4.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Flushing_Started") (enumItem "LoggedEvent"
    "Flushing_Started")

/-- `UC8_5.2/Q`:  << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop >> -/
def «UC8_5.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "Remove_Flushing_Liquid_Then_Press_Stop")

/-- `UC8_5.2/W`:  << (Message::Remove_Flushing_Liquid_Then_Press_Stop) = Message::Remove_Flushing_Liquid_Then_Press_Stop >> -/
def «UC8_5.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Remove_Flushing_Liquid_Then_Press_Stop") (enumItem
    "Message" "Remove_Flushing_Liquid_Then_Press_Stop")

/-- `UC8_5.5/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Stopped >> -/
def «UC8_5.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Flushing_Stopped")

/-- `UC8_5.5/W`:  << (LoggedEvent::Flushing_Stopped) = LoggedEvent::Flushing_Stopped >> -/
def «UC8_5.5/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Flushing_Stopped") (enumItem "LoggedEvent"
    "Flushing_Stopped")

/-- `UC1_19.2/Q`:  << I[[display_message::itm::value,now]] = Message::turn_off >> -/
def «UC1_19.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message" "turn_off")

/-- `UC1_19.2/W`:  << (Message::turn_off) = Message::turn_off >> -/
def «UC1_19.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "turn_off") (enumItem "Message" "turn_off")

/-- `UC1_19.4/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Vial_Removed >> -/
def «UC1_19.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Vial_Removed")

/-- `UC1_19.4/W`:  << (LoggedEvent::Vial_Removed) = LoggedEvent::Vial_Removed >> -/
def «UC1_19.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Vial_Removed") (enumItem "LoggedEvent" "Vial_Removed")

/-- `UC1_19a.1/Q`:  << turn_off@now >> -/
def «UC1_19a.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.turn_off) condNow

/-- `UC1_19a.2/Q`:  << I[[log_event::itm::value::what,now]] = LoggedEvent::Turned_Off >> -/
def «UC1_19a.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.log_event e.itm)
    e.value) e.what).valueAt condNow) (enumItem "LoggedEvent" "Turned_Off")

/-- `UC1_19a.2/W`:  << (LoggedEvent::Turned_Off) = LoggedEvent::Turned_Off >> -/
def «UC1_19a.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "LoggedEvent" "Turned_Off") (enumItem "LoggedEvent" "Turned_Off")

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `UC1_1.1`:  `assign display_message.itm.value := iPCA_Types::Message::No_Message` does. -/
def «sem:UC1_1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_1.1/W» e) (birth a) → («UC1_1.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_1.2`:  `send display_message.itm via display_message` does. -/
def «sem:UC1_1.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_1.1/Q» e) (birth a) → («UC1_1.1/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `UC1_1.3`:  `assign sound_type.itm.value := iPCA_Types::PcaSound::Silence` does. -/
def «sem:UC1_1.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_1.3/W» e) (birth a) → («UC1_1.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_1.4`:  `send sound_type.itm via sound_type` does. -/
def «sem:UC1_1.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_1.3/Q» e) (birth a) → («UC1_1.3/Q» e) (effectiveEnd a)) ∧ Occurs e.sound_type (effectiveEnd a)

/-- What a performance `a` of `UC1_1.5`:  `assign vial_loaded.itm.value := false` does. -/
def «sem:UC1_1.5» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_1.5/W» e) (birth a) → («UC1_1.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_1.6`:  `send vial_loaded.itm via vial_loaded` does. -/
def «sem:UC1_1.6» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_1.5/Q» e) (birth a) → («UC1_1.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_1.7`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_1.7» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_1.7/W» e) (birth a) → («UC1_1.7/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_1.8`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_1.8» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_1.7/Q» e) (birth a) → («UC1_1.7/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_1`:  `first start; then assign display_message.itm.value := iPCA_Types::Message::No_Me` does. -/
def «sem:UC1_1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 a7 a8 : Occurrence,
    CarryStart (fun _ => True) a a1 ∧ Carry («UC1_1.1/Q» e) a1 a2 ∧ Carry («UC1_1.1/Q» e) a2 a3 ∧ Carry («UC1_1.3/Q» e) a3 a4 ∧ Carry («UC1_1.3/Q» e) a4 a5 ∧ Carry («UC1_1.5/Q» e) a5 a6 ∧ Carry («UC1_1.5/Q» e) a6 a7 ∧ Carry («UC1_1.7/Q» e) a7 a8 ∧ CarryDone (fun _ => True) a8 a ∧
    «sem:UC1_1.1» e a1 ∧ «sem:UC1_1.2» e a2 ∧ «sem:UC1_1.3» e a3 ∧ «sem:UC1_1.4» e a4 ∧ «sem:UC1_1.5» e a5 ∧ «sem:UC1_1.6» e a6 ∧ «sem:UC1_1.7» e a7 ∧ «sem:UC1_1.8» e a8

/-- What a performance `a` of `EC4.1`:  `accept AadlEvent via post_fail` does. -/
def «sem:EC4.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4.1/Q» e) (birth a) → («EC4.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC4.2`:  `assign display_message.itm.value := iPCA_Types::Message::POST_failure` does. -/
def «sem:EC4.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4.2/W» e) (birth a) → («EC4.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC4.3`:  `send display_message.itm via display_message` does. -/
def «sem:EC4.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4.2/Q» e) (birth a) → («EC4.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `EC4.4`:  `assign sound_type.itm.value := iPCA_Types::PcaSound::Beep` does. -/
def «sem:EC4.4» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4.4/W» e) (birth a) → («EC4.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC4.5`:  `send sound_type.itm via sound_type` does. -/
def «sem:EC4.5» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4.4/Q» e) (birth a) → («EC4.4/Q» e) (effectiveEnd a)) ∧ Occurs e.sound_type (effectiveEnd a)

/-- What a performance `a` of `EC4.6`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC4.6» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4.6/W» e) (birth a) → («EC4.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC4.7`:  `send log_event.itm via log_event` does. -/
def «sem:EC4.7» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4.6/Q» e) (birth a) → («EC4.6/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC4`:  `first start; then accept AadlEvent via post_fail { @Assert{k=AssertKind::post; f` does. -/
def «sem:EC4» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 a7 : Occurrence,
    CarryStart («EC4.1/Q» e) a a1 ∧ Carry («EC4.1/Q» e) a1 a2 ∧ Carry («EC4.2/Q» e) a2 a3 ∧ Carry («EC4.2/Q» e) a3 a4 ∧ Carry («EC4.4/Q» e) a4 a5 ∧ Carry («EC4.4/Q» e) a5 a6 ∧ Carry («EC4.6/Q» e) a6 a7 ∧ CarryDone (fun _ => True) a7 a ∧
    «sem:EC4.1» e a1 ∧ «sem:EC4.2» e a2 ∧ «sem:EC4.3» e a3 ∧ «sem:EC4.4» e a4 ∧ «sem:EC4.5» e a5 ∧ «sem:EC4.6» e a6 ∧ «sem:EC4.7» e a7

/-- What a performance `a` of `EC4a.1`:  `assign sound_type.itm.value := iPCA_Types::PcaSound::Silence` does. -/
def «sem:EC4a.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_1.3/W» e) (birth a) → («UC1_1.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC4a.2`:  `send sound_type.itm via sound_type` does. -/
def «sem:EC4a.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_1.3/Q» e) (birth a) → («UC1_1.3/Q» e) (effectiveEnd a)) ∧ Occurs e.sound_type (effectiveEnd a)

/-- What a performance `a` of `EC4a.3`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC4a.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4a.3/W» e) (birth a) → («EC4a.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC4a.4`:  `send log_event.itm via log_event` does. -/
def «sem:EC4a.4» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4a.3/Q» e) (birth a) → («EC4a.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC4a`:  `first start; then assign sound_type.itm.value := iPCA_Types::PcaSound::Silence {` does. -/
def «sem:EC4a» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («UC1_1.3/W» e) a a1 ∧ Carry («UC1_1.3/Q» e) a1 a2 ∧ Carry («UC1_1.3/Q» e) a2 a3 ∧ Carry («EC4a.3/Q» e) a3 a4 ∧ CarryDone (fun _ => True) a4 a ∧
    «sem:EC4a.1» e a1 ∧ «sem:EC4a.2» e a2 ∧ «sem:EC4a.3» e a3 ∧ «sem:EC4a.4» e a4

/-- What a performance `a` of `EC4b.1`:  `accept AadlEvent via post_done` does. -/
def «sem:EC4b.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4b.1/Q» e) (birth a) → («EC4b.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC4b.2`:  `assign display_message.itm.value := iPCA_Types::Message::If_Beep_Press_Stop_Butt` does. -/
def «sem:EC4b.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4b.2/W» e) (birth a) → («EC4b.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC4b.3`:  `send display_message.itm via display_message` does. -/
def «sem:EC4b.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4b.2/Q» e) (birth a) → («EC4b.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `EC4b.4`:  `assign sound_type.itm.value := iPCA_Types::PcaSound::Beep` does. -/
def «sem:EC4b.4» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4.4/W» e) (birth a) → («EC4.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC4b.5`:  `send sound_type.itm via sound_type` does. -/
def «sem:EC4b.5» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4.4/Q» e) (birth a) → («EC4.4/Q» e) (effectiveEnd a)) ∧ Occurs e.sound_type (effectiveEnd a)

/-- What a performance `a` of `EC4b.6`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC4b.6» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4b.6/W» e) (birth a) → («EC4b.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC4b.7`:  `send log_event.itm via log_event` does. -/
def «sem:EC4b.7» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4b.6/Q» e) (birth a) → («EC4b.6/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC4b`:  `first start; then accept AadlEvent via post_done { @Assert{k=AssertKind::post; f` does. -/
def «sem:EC4b» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 a7 : Occurrence,
    CarryStart («EC4b.1/Q» e) a a1 ∧ Carry («EC4b.1/Q» e) a1 a2 ∧ Carry («EC4b.2/Q» e) a2 a3 ∧ Carry («EC4b.2/Q» e) a3 a4 ∧ Carry («EC4.4/Q» e) a4 a5 ∧ Carry («EC4.4/Q» e) a5 a6 ∧ Carry («EC4b.6/Q» e) a6 a7 ∧ CarryDone (fun _ => True) a7 a ∧
    «sem:EC4b.1» e a1 ∧ «sem:EC4b.2» e a2 ∧ «sem:EC4b.3» e a3 ∧ «sem:EC4b.4» e a4 ∧ «sem:EC4b.5» e a5 ∧ «sem:EC4b.6» e a6 ∧ «sem:EC4b.7» e a7

/-- What a performance `a` of `UC1_2.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:UC1_2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_2.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.2/W» e) (birth a) → («UC1_2.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_2.3`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_2.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.2/Q» e) (birth a) → («UC1_2.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_2`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:UC1_2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («UC1_2.1/Q» e) a a1 ∧ Carry («UC1_2.1/Q» e) a1 a2 ∧ Carry («UC1_2.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:UC1_2.1» e a1 ∧ «sem:UC1_2.2» e a2 ∧ «sem:UC1_2.3» e a3

/-- What a performance `a` of `EC17.1`:  `assign display_message.itm.value := iPCA_Types::Message::Sound_Failure` does. -/
def «sem:EC17.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17.1/W» e) (birth a) → («EC17.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC17.2`:  `send display_message.itm via display_message` does. -/
def «sem:EC17.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17.1/Q» e) (birth a) → («EC17.1/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `EC17.3`:  `assign sound_type.itm.value := iPCA_Types::PcaSound::Silence` does. -/
def «sem:EC17.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_1.3/W» e) (birth a) → («UC1_1.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC17.4`:  `send sound_type.itm via sound_type` does. -/
def «sem:EC17.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_1.3/Q» e) (birth a) → («UC1_1.3/Q» e) (effectiveEnd a)) ∧ Occurs e.sound_type (effectiveEnd a)

/-- What a performance `a` of `EC17.5`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC17.5» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17.5/W» e) (birth a) → («EC17.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC17.6`:  `send log_event.itm via log_event` does. -/
def «sem:EC17.6» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17.5/Q» e) (birth a) → («EC17.5/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC17`:  `first start; then assign display_message.itm.value := iPCA_Types::Message::Sound` does. -/
def «sem:EC17» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («EC17.1/W» e) a a1 ∧ Carry («EC17.1/Q» e) a1 a2 ∧ Carry («EC17.1/Q» e) a2 a3 ∧ Carry («UC1_1.3/Q» e) a3 a4 ∧ Carry («UC1_1.3/Q» e) a4 a5 ∧ Carry («EC17.5/Q» e) a5 a6 ∧ CarryDone (fun _ => True) a6 a ∧
    «sem:EC17.1» e a1 ∧ «sem:EC17.2» e a2 ∧ «sem:EC17.3» e a3 ∧ «sem:EC17.4» e a4 ∧ «sem:EC17.5» e a5 ∧ «sem:EC17.6» e a6

/-- What a performance `a` of `EC17a_stop_button_pressed.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:EC17a_stop_button_pressed.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC17a_stop_button_pressed.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC17a_stop_button_pressed.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17a_stop_button_pressed.2/W» e) (birth a) → («EC17a_stop_button_pressed.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC17a_stop_button_pressed.3`:  `send log_event.itm via log_event` does. -/
def «sem:EC17a_stop_button_pressed.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17a_stop_button_pressed.2/Q» e) (birth a) → («EC17a_stop_button_pressed.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC17a_stop_button_pressed`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:EC17a_stop_button_pressed» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («UC1_2.1/Q» e) a a1 ∧ Carry («UC1_2.1/Q» e) a1 a2 ∧ Carry («EC17a_stop_button_pressed.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC17a_stop_button_pressed.1» e a1 ∧ «sem:EC17a_stop_button_pressed.2» e a2 ∧ «sem:EC17a_stop_button_pressed.3» e a3

/-- What a performance `a` of `EC17a_timeout.1`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC17a_timeout.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4a.3/W» e) (birth a) → («EC4a.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC17a_timeout.2`:  `send log_event.itm via log_event` does. -/
def «sem:EC17a_timeout.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4a.3/Q» e) (birth a) → («EC4a.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC17a_timeout`:  `first start; then assign log_event.itm.value := new iPCA_Types::EventRecord( sec` does. -/
def «sem:EC17a_timeout» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («EC4a.3/W» e) a a1 ∧ Carry («EC4a.3/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:EC17a_timeout.1» e a1 ∧ «sem:EC17a_timeout.2» e a2

/-- What a performance `a` of `UC1_3.1`:  `assign display_message.itm.value := iPCA_Types::Message::Scan_Badge` does. -/
def «sem:UC1_3.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_3.1/W» e) (birth a) → («UC1_3.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_3.2`:  `send display_message.itm via display_message` does. -/
def «sem:UC1_3.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_3.1/Q» e) (birth a) → («UC1_3.1/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `UC1_3.3`:  `send new AadlEvent() via do_scan` does. -/
def «sem:UC1_3.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_3.1/Q» e) (birth a) → («UC1_3.1/Q» e) (effectiveEnd a)) ∧ Occurs e.do_scan (effectiveEnd a)

/-- What a performance `a` of `UC1_3`:  `first start; then assign display_message.itm.value := iPCA_Types::Message::Scan_` does. -/
def «sem:UC1_3» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart (fun _ => True) a a1 ∧ Carry («UC1_3.1/Q» e) a1 a2 ∧ Carry («UC1_3.1/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:UC1_3.1» e a1 ∧ «sem:UC1_3.2» e a2 ∧ «sem:UC1_3.3» e a3

/-- What a performance `a` of `UC1_3a.1`:  `accept AadlEvent via scan_done` does. -/
def «sem:UC1_3a.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_3a.1/Q» e) (birth a) → («UC1_3a.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_3a.2`:  `send new AadlEvent() via authenticate_clinician` does. -/
def «sem:UC1_3a.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_3a.1/Q» e) (birth a) → («UC1_3a.1/Q» e) (effectiveEnd a)) ∧ Occurs e.authenticate_clinician (effectiveEnd a)

/-- What a performance `a` of `UC1_3a.3`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_3a.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_3a.3/W» e) (birth a) → («UC1_3a.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_3a.4`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_3a.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_3a.3/Q» e) (birth a) → («UC1_3a.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_3a`:  `first start; then accept AadlEvent via scan_done { @Assert{k=AssertKind::post; f` does. -/
def «sem:UC1_3a» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («UC1_3a.1/Q» e) a a1 ∧ Carry («UC1_3a.1/Q» e) a1 a2 ∧ Carry («UC1_3a.1/Q» e) a2 a3 ∧ Carry («UC1_3a.3/Q» e) a3 a4 ∧ CarryDone (fun _ => True) a4 a ∧
    «sem:UC1_3a.1» e a1 ∧ «sem:UC1_3a.2» e a2 ∧ «sem:UC1_3a.3» e a3 ∧ «sem:UC1_3a.4» e a4

/-- What a performance `a` of `UC1_3_rescan.1`:  `assign display_message.itm.value := iPCA_Types::Message::Scan_Badge_Or_Check_Sca` does. -/
def «sem:UC1_3_rescan.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_3_rescan.1/W» e) (birth a) → («UC1_3_rescan.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_3_rescan.2`:  `send display_message.itm via display_message` does. -/
def «sem:UC1_3_rescan.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_3_rescan.1/Q» e) (birth a) → («UC1_3_rescan.1/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `UC1_3_rescan.3`:  `send new AadlEvent() via do_scan` does. -/
def «sem:UC1_3_rescan.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_3_rescan.1/Q» e) (birth a) → («UC1_3_rescan.1/Q» e) (effectiveEnd a)) ∧ Occurs e.do_scan (effectiveEnd a)

/-- What a performance `a` of `UC1_3_rescan`:  `first start; then assign display_message.itm.value := iPCA_Types::Message::Scan_` does. -/
def «sem:UC1_3_rescan» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («UC1_3_rescan.1/W» e) a a1 ∧ Carry («UC1_3_rescan.1/Q» e) a1 a2 ∧ Carry («UC1_3_rescan.1/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:UC1_3_rescan.1» e a1 ∧ «sem:UC1_3_rescan.2» e a2 ∧ «sem:UC1_3_rescan.3» e a3

/-- What a performance `a` of `UC1_4.1`:  `accept AadlEvent via authentication_pass` does. -/
def «sem:UC1_4.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_4.1/Q» e) (birth a) → («UC1_4.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_4.2`:  `assign display_message.itm.value := iPCA_Types::Message::Scan_Wristband` does. -/
def «sem:UC1_4.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_4.2/W» e) (birth a) → («UC1_4.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_4.3`:  `send display_message.itm via display_message` does. -/
def «sem:UC1_4.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_4.2/Q» e) (birth a) → («UC1_4.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `UC1_4.4`:  `send new AadlEvent() via do_scan` does. -/
def «sem:UC1_4.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_4.2/Q» e) (birth a) → («UC1_4.2/Q» e) (effectiveEnd a)) ∧ Occurs e.do_scan (effectiveEnd a)

/-- What a performance `a` of `UC1_4.5`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_4.5» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_4.5/W» e) (birth a) → («UC1_4.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_4.6`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_4.6» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_4.5/Q» e) (birth a) → («UC1_4.5/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_4`:  `first start; then accept AadlEvent via authentication_pass { @Assert{k=AssertKin` does. -/
def «sem:UC1_4» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («UC1_4.1/Q» e) a a1 ∧ Carry («UC1_4.1/Q» e) a1 a2 ∧ Carry («UC1_4.2/Q» e) a2 a3 ∧ Carry («UC1_4.2/Q» e) a3 a4 ∧ Carry («UC1_4.2/Q» e) a4 a5 ∧ Carry («UC1_4.5/Q» e) a5 a6 ∧ CarryDone (fun _ => True) a6 a ∧
    «sem:UC1_4.1» e a1 ∧ «sem:UC1_4.2» e a2 ∧ «sem:UC1_4.3» e a3 ∧ «sem:UC1_4.4» e a4 ∧ «sem:UC1_4.5» e a5 ∧ «sem:UC1_4.6» e a6

/-- What a performance `a` of `EC14.1`:  `accept AadlEvent via authentication_fail` does. -/
def «sem:EC14.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC14.1/Q» e) (birth a) → («EC14.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC14.2`:  `assign display_message.itm.value := iPCA_Types::Message::Clinician_Not_Authentic` does. -/
def «sem:EC14.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC14.2/W» e) (birth a) → («EC14.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC14.3`:  `send display_message.itm via display_message` does. -/
def «sem:EC14.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC14.2/Q» e) (birth a) → («EC14.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `EC14.4`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC14.4» (e : Env) (a : Occurrence) : Prop :=
  ((«EC14.4/W» e) (birth a) → («EC14.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC14.5`:  `send log_event.itm via log_event` does. -/
def «sem:EC14.5» (e : Env) (a : Occurrence) : Prop :=
  ((«EC14.4/Q» e) (birth a) → («EC14.4/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC14`:  `first start; then accept AadlEvent via authentication_fail { @Assert{k=AssertKin` does. -/
def «sem:EC14» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 : Occurrence,
    CarryStart («EC14.1/Q» e) a a1 ∧ Carry («EC14.1/Q» e) a1 a2 ∧ Carry («EC14.2/Q» e) a2 a3 ∧ Carry («EC14.2/Q» e) a3 a4 ∧ Carry («EC14.4/Q» e) a4 a5 ∧ CarryDone (fun _ => True) a5 a ∧
    «sem:EC14.1» e a1 ∧ «sem:EC14.2» e a2 ∧ «sem:EC14.3» e a3 ∧ «sem:EC14.4» e a4 ∧ «sem:EC14.5» e a5

/-- What a performance `a` of `EC14a_stop_button_pressed.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:EC14a_stop_button_pressed.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC14a_stop_button_pressed.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC14a_stop_button_pressed.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17a_stop_button_pressed.2/W» e) (birth a) → («EC17a_stop_button_pressed.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC14a_stop_button_pressed.3`:  `send log_event.itm via log_event` does. -/
def «sem:EC14a_stop_button_pressed.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17a_stop_button_pressed.2/Q» e) (birth a) → («EC17a_stop_button_pressed.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC14a_stop_button_pressed`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:EC14a_stop_button_pressed» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («UC1_2.1/Q» e) a a1 ∧ Carry («UC1_2.1/Q» e) a1 a2 ∧ Carry («EC17a_stop_button_pressed.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC14a_stop_button_pressed.1» e a1 ∧ «sem:EC14a_stop_button_pressed.2» e a2 ∧ «sem:EC14a_stop_button_pressed.3» e a3

/-- What a performance `a` of `EC14a_timeout.1`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC14a_timeout.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4a.3/W» e) (birth a) → («EC4a.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC14a_timeout.2`:  `send log_event.itm via log_event` does. -/
def «sem:EC14a_timeout.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4a.3/Q» e) (birth a) → («EC4a.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC14a_timeout`:  `first start; then assign log_event.itm.value := new iPCA_Types::EventRecord( sec` does. -/
def «sem:EC14a_timeout» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («EC4a.3/W» e) a a1 ∧ Carry («EC4a.3/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:EC14a_timeout.1» e a1 ∧ «sem:EC14a_timeout.2» e a2

/-- What a performance `a` of `UC1_5.1`:  `accept AadlEvent via scan_done` does. -/
def «sem:UC1_5.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_3a.1/Q» e) (birth a) → («UC1_3a.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_5.2`:  `send new AadlEvent() via authenticate_patient` does. -/
def «sem:UC1_5.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_3a.1/Q» e) (birth a) → («UC1_3a.1/Q» e) (effectiveEnd a)) ∧ Occurs e.authenticate_patient (effectiveEnd a)

/-- What a performance `a` of `UC1_5.3`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_5.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_5.3/W» e) (birth a) → («UC1_5.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_5.4`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_5.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_5.3/Q» e) (birth a) → («UC1_5.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_5`:  `first start; then accept AadlEvent via scan_done { @Assert{k=AssertKind::post; f` does. -/
def «sem:UC1_5» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («UC1_3a.1/Q» e) a a1 ∧ Carry («UC1_3a.1/Q» e) a1 a2 ∧ Carry («UC1_3a.1/Q» e) a2 a3 ∧ Carry («UC1_5.3/Q» e) a3 a4 ∧ CarryDone (fun _ => True) a4 a ∧
    «sem:UC1_5.1» e a1 ∧ «sem:UC1_5.2» e a2 ∧ «sem:UC1_5.3» e a3 ∧ «sem:UC1_5.4» e a4

/-- What a performance `a` of `UC1_6.1`:  `accept AadlEvent via authentication_pass` does. -/
def «sem:UC1_6.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_4.1/Q» e) (birth a) → («UC1_4.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_6.2`:  `assign display_message.itm.value := iPCA_Types::Message::Scan_Rx` does. -/
def «sem:UC1_6.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_6.2/W» e) (birth a) → («UC1_6.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_6.3`:  `send display_message.itm via display_message` does. -/
def «sem:UC1_6.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_6.2/Q» e) (birth a) → («UC1_6.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `UC1_6.4`:  `send new AadlEvent() via do_scan` does. -/
def «sem:UC1_6.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_6.2/Q» e) (birth a) → («UC1_6.2/Q» e) (effectiveEnd a)) ∧ Occurs e.do_scan (effectiveEnd a)

/-- What a performance `a` of `UC1_6.5`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_6.5» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_6.5/W» e) (birth a) → («UC1_6.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_6.6`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_6.6» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_6.5/Q» e) (birth a) → («UC1_6.5/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_6`:  `first start; then accept AadlEvent via authentication_pass { @Assert{k=AssertKin` does. -/
def «sem:UC1_6» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («UC1_4.1/Q» e) a a1 ∧ Carry («UC1_4.1/Q» e) a1 a2 ∧ Carry («UC1_6.2/Q» e) a2 a3 ∧ Carry («UC1_6.2/Q» e) a3 a4 ∧ Carry («UC1_6.2/Q» e) a4 a5 ∧ Carry («UC1_6.5/Q» e) a5 a6 ∧ CarryDone (fun _ => True) a6 a ∧
    «sem:UC1_6.1» e a1 ∧ «sem:UC1_6.2» e a2 ∧ «sem:UC1_6.3» e a3 ∧ «sem:UC1_6.4» e a4 ∧ «sem:UC1_6.5» e a5 ∧ «sem:UC1_6.6» e a6

/-- What a performance `a` of `EC15.1`:  `accept AadlEvent via authentication_fail` does. -/
def «sem:EC15.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC14.1/Q» e) (birth a) → («EC14.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC15.2`:  `assign display_message.itm.value := iPCA_Types::Message::Patient_Not_Authenticat` does. -/
def «sem:EC15.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC15.2/W» e) (birth a) → («EC15.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC15.3`:  `send display_message.itm via display_message` does. -/
def «sem:EC15.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC15.2/Q» e) (birth a) → («EC15.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `EC15.4`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC15.4» (e : Env) (a : Occurrence) : Prop :=
  ((«EC15.4/W» e) (birth a) → («EC15.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC15.5`:  `send log_event.itm via log_event` does. -/
def «sem:EC15.5» (e : Env) (a : Occurrence) : Prop :=
  ((«EC15.4/Q» e) (birth a) → («EC15.4/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC15`:  `first start; then accept AadlEvent via authentication_fail { @Assert{k=AssertKin` does. -/
def «sem:EC15» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 : Occurrence,
    CarryStart («EC14.1/Q» e) a a1 ∧ Carry («EC14.1/Q» e) a1 a2 ∧ Carry («EC15.2/Q» e) a2 a3 ∧ Carry («EC15.2/Q» e) a3 a4 ∧ Carry («EC15.4/Q» e) a4 a5 ∧ CarryDone (fun _ => True) a5 a ∧
    «sem:EC15.1» e a1 ∧ «sem:EC15.2» e a2 ∧ «sem:EC15.3» e a3 ∧ «sem:EC15.4» e a4 ∧ «sem:EC15.5» e a5

/-- What a performance `a` of `EC15a_stop_button_pressed.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:EC15a_stop_button_pressed.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC15a_stop_button_pressed.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC15a_stop_button_pressed.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17a_stop_button_pressed.2/W» e) (birth a) → («EC17a_stop_button_pressed.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC15a_stop_button_pressed.3`:  `send log_event.itm via log_event` does. -/
def «sem:EC15a_stop_button_pressed.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17a_stop_button_pressed.2/Q» e) (birth a) → («EC17a_stop_button_pressed.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC15a_stop_button_pressed`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:EC15a_stop_button_pressed» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («UC1_2.1/Q» e) a a1 ∧ Carry («UC1_2.1/Q» e) a1 a2 ∧ Carry («EC17a_stop_button_pressed.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC15a_stop_button_pressed.1» e a1 ∧ «sem:EC15a_stop_button_pressed.2» e a2 ∧ «sem:EC15a_stop_button_pressed.3» e a3

/-- What a performance `a` of `EC15a_timeout.1`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC15a_timeout.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4a.3/W» e) (birth a) → («EC4a.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC15a_timeout.2`:  `send log_event.itm via log_event` does. -/
def «sem:EC15a_timeout.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4a.3/Q» e) (birth a) → («EC4a.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC15a_timeout`:  `first start; then assign log_event.itm.value := new iPCA_Types::EventRecord( sec` does. -/
def «sem:EC15a_timeout» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («EC4a.3/W» e) a a1 ∧ Carry («EC4a.3/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:EC15a_timeout.1» e a1 ∧ «sem:EC15a_timeout.2» e a2

/-- What a performance `a` of `UC1_7.1`:  `accept AadlEvent via scan_done` does. -/
def «sem:UC1_7.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_3a.1/Q» e) (birth a) → («UC1_3a.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_7.2`:  `send new AadlEvent() via authenticate_prescription` does. -/
def «sem:UC1_7.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_3a.1/Q» e) (birth a) → («UC1_3a.1/Q» e) (effectiveEnd a)) ∧ Occurs e.authenticate_prescription (effectiveEnd a)

/-- What a performance `a` of `UC1_7.3`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_7.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_7.3/W» e) (birth a) → («UC1_7.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_7.4`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_7.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_7.3/Q» e) (birth a) → («UC1_7.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_7`:  `first start; then accept AadlEvent via scan_done { @Assert{k=AssertKind::post; f` does. -/
def «sem:UC1_7» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («UC1_3a.1/Q» e) a a1 ∧ Carry («UC1_3a.1/Q» e) a1 a2 ∧ Carry («UC1_3a.1/Q» e) a2 a3 ∧ Carry («UC1_7.3/Q» e) a3 a4 ∧ CarryDone (fun _ => True) a4 a ∧
    «sem:UC1_7.1» e a1 ∧ «sem:UC1_7.2» e a2 ∧ «sem:UC1_7.3» e a3 ∧ «sem:UC1_7.4» e a4

/-- What a performance `a` of `UC1_8.1`:  `accept AadlEvent via authentication_pass` does. -/
def «sem:UC1_8.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_4.1/Q» e) (birth a) → («UC1_4.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_8.2`:  `send new AadlEvent() via check_prescription` does. -/
def «sem:UC1_8.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_4.1/Q» e) (birth a) → («UC1_4.1/Q» e) (effectiveEnd a)) ∧ Occurs e.check_prescription (effectiveEnd a)

/-- What a performance `a` of `UC1_8.3`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_8.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_8.3/W» e) (birth a) → («UC1_8.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_8.4`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_8.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_8.3/Q» e) (birth a) → («UC1_8.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_8`:  `first start; then accept AadlEvent via authentication_pass { @Assert{k=AssertKin` does. -/
def «sem:UC1_8» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («UC1_4.1/Q» e) a a1 ∧ Carry («UC1_4.1/Q» e) a1 a2 ∧ Carry («UC1_4.1/Q» e) a2 a3 ∧ Carry («UC1_8.3/Q» e) a3 a4 ∧ CarryDone (fun _ => True) a4 a ∧
    «sem:UC1_8.1» e a1 ∧ «sem:UC1_8.2» e a2 ∧ «sem:UC1_8.3» e a3 ∧ «sem:UC1_8.4» e a4

/-- What a performance `a` of `EC16.1`:  `accept AadlEvent via authentication_fail` does. -/
def «sem:EC16.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC14.1/Q» e) (birth a) → («EC14.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC16.2`:  `assign display_message.itm.value := iPCA_Types::Message::Prescription_Not_Authen` does. -/
def «sem:EC16.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC16.2/W» e) (birth a) → («EC16.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC16.3`:  `send display_message.itm via display_message` does. -/
def «sem:EC16.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC16.2/Q» e) (birth a) → («EC16.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `EC16.4`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC16.4» (e : Env) (a : Occurrence) : Prop :=
  ((«EC16.4/W» e) (birth a) → («EC16.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC16.5`:  `send log_event.itm via log_event` does. -/
def «sem:EC16.5» (e : Env) (a : Occurrence) : Prop :=
  ((«EC16.4/Q» e) (birth a) → («EC16.4/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC16`:  `first start; then accept AadlEvent via authentication_fail { @Assert{k=AssertKin` does. -/
def «sem:EC16» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 : Occurrence,
    CarryStart («EC14.1/Q» e) a a1 ∧ Carry («EC14.1/Q» e) a1 a2 ∧ Carry («EC16.2/Q» e) a2 a3 ∧ Carry («EC16.2/Q» e) a3 a4 ∧ Carry («EC16.4/Q» e) a4 a5 ∧ CarryDone (fun _ => True) a5 a ∧
    «sem:EC16.1» e a1 ∧ «sem:EC16.2» e a2 ∧ «sem:EC16.3» e a3 ∧ «sem:EC16.4» e a4 ∧ «sem:EC16.5» e a5

/-- What a performance `a` of `EC16a_stop_button_pressed.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:EC16a_stop_button_pressed.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC16a_stop_button_pressed.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC16a_stop_button_pressed.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17a_stop_button_pressed.2/W» e) (birth a) → («EC17a_stop_button_pressed.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC16a_stop_button_pressed.3`:  `send log_event.itm via log_event` does. -/
def «sem:EC16a_stop_button_pressed.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17a_stop_button_pressed.2/Q» e) (birth a) → («EC17a_stop_button_pressed.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC16a_stop_button_pressed`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:EC16a_stop_button_pressed» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («UC1_2.1/Q» e) a a1 ∧ Carry («UC1_2.1/Q» e) a1 a2 ∧ Carry («EC17a_stop_button_pressed.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC16a_stop_button_pressed.1» e a1 ∧ «sem:EC16a_stop_button_pressed.2» e a2 ∧ «sem:EC16a_stop_button_pressed.3» e a3

/-- What a performance `a` of `EC16a_timeout.1`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC16a_timeout.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4a.3/W» e) (birth a) → («EC4a.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC16a_timeout.2`:  `send log_event.itm via log_event` does. -/
def «sem:EC16a_timeout.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4a.3/Q» e) (birth a) → («EC4a.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC16a_timeout`:  `first start; then assign log_event.itm.value := new iPCA_Types::EventRecord( sec` does. -/
def «sem:EC16a_timeout» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («EC4a.3/W» e) a a1 ∧ Carry («EC4a.3/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:EC16a_timeout.1» e a1 ∧ «sem:EC16a_timeout.2» e a2

/-- What a performance `a` of `UC1_9a.1`:  `accept AadlEvent via drug_not_in_library` does. -/
def «sem:UC1_9a.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_9a.1/Q» e) (birth a) → («UC1_9a.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_9a.2`:  `assign display_message.itm.value := iPCA_Types::Message::drug_not_in_library` does. -/
def «sem:UC1_9a.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_9a.2/W» e) (birth a) → («UC1_9a.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_9a.3`:  `send display_message.itm via display_message` does. -/
def «sem:UC1_9a.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_9a.2/Q» e) (birth a) → («UC1_9a.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `UC1_9a.4`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_9a.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_9a.4/W» e) (birth a) → («UC1_9a.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_9a.5`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_9a.5» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_9a.4/Q» e) (birth a) → («UC1_9a.4/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_9a`:  `first start; then accept AadlEvent via drug_not_in_library { @Assert{k=AssertKin` does. -/
def «sem:UC1_9a» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 : Occurrence,
    CarryStart («UC1_9a.1/Q» e) a a1 ∧ Carry («UC1_9a.1/Q» e) a1 a2 ∧ Carry («UC1_9a.2/Q» e) a2 a3 ∧ Carry («UC1_9a.2/Q» e) a3 a4 ∧ Carry («UC1_9a.4/Q» e) a4 a5 ∧ CarryDone (fun _ => True) a5 a ∧
    «sem:UC1_9a.1» e a1 ∧ «sem:UC1_9a.2» e a2 ∧ «sem:UC1_9a.3» e a3 ∧ «sem:UC1_9a.4» e a4 ∧ «sem:UC1_9a.5» e a5

/-- What a performance `a` of `UC1_9b_stop_button_pressed.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:UC1_9b_stop_button_pressed.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_9b_stop_button_pressed.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_9b_stop_button_pressed.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17a_stop_button_pressed.2/W» e) (birth a) → («EC17a_stop_button_pressed.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_9b_stop_button_pressed.3`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_9b_stop_button_pressed.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17a_stop_button_pressed.2/Q» e) (birth a) → («EC17a_stop_button_pressed.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_9b_stop_button_pressed`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:UC1_9b_stop_button_pressed» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («UC1_2.1/Q» e) a a1 ∧ Carry («UC1_2.1/Q» e) a1 a2 ∧ Carry («EC17a_stop_button_pressed.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:UC1_9b_stop_button_pressed.1» e a1 ∧ «sem:UC1_9b_stop_button_pressed.2» e a2 ∧ «sem:UC1_9b_stop_button_pressed.3» e a3

/-- What a performance `a` of `UC1_9b_timeout.1`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_9b_timeout.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4a.3/W» e) (birth a) → («EC4a.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_9b_timeout.2`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_9b_timeout.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4a.3/Q» e) (birth a) → («EC4a.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_9b_timeout`:  `first start; then assign log_event.itm.value := new iPCA_Types::EventRecord( sec` does. -/
def «sem:UC1_9b_timeout» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («EC4a.3/W» e) a a1 ∧ Carry («EC4a.3/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:UC1_9b_timeout.1» e a1 ∧ «sem:UC1_9b_timeout.2» e a2

/-- What a performance `a` of `EC3.1`:  `accept AadlEvent via hard_limit_violated` does. -/
def «sem:EC3.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC3.1/Q» e) (birth a) → («EC3.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC3.2`:  `assign display_message.itm.value := iPCA_Types::Message::hard_limit_violated` does. -/
def «sem:EC3.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC3.2/W» e) (birth a) → («EC3.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC3.3`:  `send display_message.itm via display_message` does. -/
def «sem:EC3.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC3.2/Q» e) (birth a) → («EC3.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `EC3.4`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC3.4» (e : Env) (a : Occurrence) : Prop :=
  ((«EC3.4/W» e) (birth a) → («EC3.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC3.5`:  `send log_event.itm via log_event` does. -/
def «sem:EC3.5» (e : Env) (a : Occurrence) : Prop :=
  ((«EC3.4/Q» e) (birth a) → («EC3.4/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC3`:  `first start; then accept AadlEvent via hard_limit_violated { @Assert{k=AssertKin` does. -/
def «sem:EC3» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 : Occurrence,
    CarryStart («EC3.1/Q» e) a a1 ∧ Carry («EC3.1/Q» e) a1 a2 ∧ Carry («EC3.2/Q» e) a2 a3 ∧ Carry («EC3.2/Q» e) a3 a4 ∧ Carry («EC3.4/Q» e) a4 a5 ∧ CarryDone (fun _ => True) a5 a ∧
    «sem:EC3.1» e a1 ∧ «sem:EC3.2» e a2 ∧ «sem:EC3.3» e a3 ∧ «sem:EC3.4» e a4 ∧ «sem:EC3.5» e a5

/-- What a performance `a` of `EC3a_stop_button_pressed.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:EC3a_stop_button_pressed.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC3a_stop_button_pressed.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC3a_stop_button_pressed.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17a_stop_button_pressed.2/W» e) (birth a) → («EC17a_stop_button_pressed.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC3a_stop_button_pressed.3`:  `send log_event.itm via log_event` does. -/
def «sem:EC3a_stop_button_pressed.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17a_stop_button_pressed.2/Q» e) (birth a) → («EC17a_stop_button_pressed.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC3a_stop_button_pressed`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:EC3a_stop_button_pressed» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («UC1_2.1/Q» e) a a1 ∧ Carry («UC1_2.1/Q» e) a1 a2 ∧ Carry («EC17a_stop_button_pressed.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC3a_stop_button_pressed.1» e a1 ∧ «sem:EC3a_stop_button_pressed.2» e a2 ∧ «sem:EC3a_stop_button_pressed.3» e a3

/-- What a performance `a` of `EC3a_timeout.1`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC3a_timeout.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4a.3/W» e) (birth a) → («EC4a.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC3a_timeout.2`:  `send log_event.itm via log_event` does. -/
def «sem:EC3a_timeout.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4a.3/Q» e) (birth a) → («EC4a.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC3a_timeout`:  `first start; then assign log_event.itm.value := new iPCA_Types::EventRecord( sec` does. -/
def «sem:EC3a_timeout» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («EC4a.3/W» e) a a1 ∧ Carry («EC4a.3/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:EC3a_timeout.1» e a1 ∧ «sem:EC3a_timeout.2» e a2

/-- What a performance `a` of `EC2.1`:  `accept AadlEvent via reject_soft_limit_exception` does. -/
def «sem:EC2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC2.1/Q» e) (birth a) → («EC2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC2.2`:  `assign display_message.itm.value := iPCA_Types::Message::Soft_Limit_Rejected` does. -/
def «sem:EC2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC2.2/W» e) (birth a) → («EC2.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC2.3`:  `send display_message.itm via display_message` does. -/
def «sem:EC2.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC2.2/Q» e) (birth a) → («EC2.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `EC2.4`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC2.4» (e : Env) (a : Occurrence) : Prop :=
  ((«EC2.4/W» e) (birth a) → («EC2.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC2.5`:  `send log_event.itm via log_event` does. -/
def «sem:EC2.5» (e : Env) (a : Occurrence) : Prop :=
  ((«EC2.4/Q» e) (birth a) → («EC2.4/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC2`:  `first start; then accept AadlEvent via reject_soft_limit_exception { @Assert{k=A` does. -/
def «sem:EC2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 : Occurrence,
    CarryStart («EC2.1/Q» e) a a1 ∧ Carry («EC2.1/Q» e) a1 a2 ∧ Carry («EC2.2/Q» e) a2 a3 ∧ Carry («EC2.2/Q» e) a3 a4 ∧ Carry («EC2.4/Q» e) a4 a5 ∧ CarryDone (fun _ => True) a5 a ∧
    «sem:EC2.1» e a1 ∧ «sem:EC2.2» e a2 ∧ «sem:EC2.3» e a3 ∧ «sem:EC2.4» e a4 ∧ «sem:EC2.5» e a5

/-- What a performance `a` of `EC2a_stop_button_pressed.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:EC2a_stop_button_pressed.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC2a_stop_button_pressed.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC2a_stop_button_pressed.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17a_stop_button_pressed.2/W» e) (birth a) → («EC17a_stop_button_pressed.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC2a_stop_button_pressed.3`:  `send log_event.itm via log_event` does. -/
def «sem:EC2a_stop_button_pressed.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17a_stop_button_pressed.2/Q» e) (birth a) → («EC17a_stop_button_pressed.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC2a_stop_button_pressed`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:EC2a_stop_button_pressed» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («UC1_2.1/Q» e) a a1 ∧ Carry («UC1_2.1/Q» e) a1 a2 ∧ Carry («EC17a_stop_button_pressed.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC2a_stop_button_pressed.1» e a1 ∧ «sem:EC2a_stop_button_pressed.2» e a2 ∧ «sem:EC2a_stop_button_pressed.3» e a3

/-- What a performance `a` of `EC2a_timeout.1`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC2a_timeout.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4a.3/W» e) (birth a) → («EC4a.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC2a_timeout.2`:  `send log_event.itm via log_event` does. -/
def «sem:EC2a_timeout.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4a.3/Q» e) (birth a) → («EC4a.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC2a_timeout`:  `first start; then assign log_event.itm.value := new iPCA_Types::EventRecord( sec` does. -/
def «sem:EC2a_timeout» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («EC4a.3/W» e) a a1 ∧ Carry («EC4a.3/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:EC2a_timeout.1» e a1 ∧ «sem:EC2a_timeout.2» e a2

/-- What a performance `a` of `UC1_9c.1`:  `accept AadlEvent via prescription_okay` does. -/
def «sem:UC1_9c.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_9c.1/Q» e) (birth a) → («UC1_9c.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_9c.2`:  `assign display_message.itm.value := iPCA_Types::Message::Insert_Vial_Close_Door_` does. -/
def «sem:UC1_9c.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_9c.2/W» e) (birth a) → («UC1_9c.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_9c.3`:  `send display_message.itm via display_message` does. -/
def «sem:UC1_9c.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_9c.2/Q» e) (birth a) → («UC1_9c.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `UC1_9c.4`:  `send new AadlEvent() via begin_infusion` does. -/
def «sem:UC1_9c.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_9c.2/Q» e) (birth a) → («UC1_9c.2/Q» e) (effectiveEnd a)) ∧ Occurs e.begin_infusion (effectiveEnd a)

/-- What a performance `a` of `UC1_9c.5`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_9c.5» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_9c.5/W» e) (birth a) → («UC1_9c.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_9c.6`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_9c.6» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_9c.5/Q» e) (birth a) → («UC1_9c.5/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_9c`:  `first start; then accept AadlEvent via prescription_okay { @Assert{k=AssertKind:` does. -/
def «sem:UC1_9c» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («UC1_9c.1/Q» e) a a1 ∧ Carry («UC1_9c.1/Q» e) a1 a2 ∧ Carry («UC1_9c.2/Q» e) a2 a3 ∧ Carry («UC1_9c.2/Q» e) a3 a4 ∧ Carry («UC1_9c.2/Q» e) a4 a5 ∧ Carry («UC1_9c.5/Q» e) a5 a6 ∧ CarryDone (M_UC1_10_display_insert_vial e) a6 a ∧
    «sem:UC1_9c.1» e a1 ∧ «sem:UC1_9c.2» e a2 ∧ «sem:UC1_9c.3» e a3 ∧ «sem:UC1_9c.4» e a4 ∧ «sem:UC1_9c.5» e a5 ∧ «sem:UC1_9c.6» e a6

/-- What a performance `a` of `UC1_10.1`:  `accept AadlEvent via door_closed` does. -/
def «sem:UC1_10.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_10.1/Q» e) (birth a) → («UC1_10.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_10.2`:  `assign display_message.itm.value := iPCA_Types::Message::Attach_Tube` does. -/
def «sem:UC1_10.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_10.2/W» e) (birth a) → («UC1_10.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_10.3`:  `send display_message.itm via display_message` does. -/
def «sem:UC1_10.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_10.2/Q» e) (birth a) → («UC1_10.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `UC1_10.4`:  `assign vial_loaded.itm.value := true` does. -/
def «sem:UC1_10.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_10.4/W» e) (birth a) → («UC1_10.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_10.5`:  `send vial_loaded.itm via vial_loaded` does. -/
def «sem:UC1_10.5» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_10.4/Q» e) (birth a) → («UC1_10.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_10.6`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_10.6» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_10.6/W» e) (birth a) → («UC1_10.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_10.7`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_10.7» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_10.6/Q» e) (birth a) → («UC1_10.6/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_10`:  `first start; then accept AadlEvent via door_closed { @Assert{k=AssertKind::post;` does. -/
def «sem:UC1_10» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 a7 : Occurrence,
    CarryStart («UC1_10.1/Q» e) a a1 ∧ Carry («UC1_10.1/Q» e) a1 a2 ∧ Carry («UC1_10.2/Q» e) a2 a3 ∧ Carry («UC1_10.2/Q» e) a3 a4 ∧ Carry («UC1_10.4/Q» e) a4 a5 ∧ Carry («UC1_10.4/Q» e) a5 a6 ∧ Carry («UC1_10.6/Q» e) a6 a7 ∧ CarryDone (M_UC1_10_display_insert_vial e) a7 a ∧
    «sem:UC1_10.1» e a1 ∧ «sem:UC1_10.2» e a2 ∧ «sem:UC1_10.3» e a3 ∧ «sem:UC1_10.4» e a4 ∧ «sem:UC1_10.5» e a5 ∧ «sem:UC1_10.6» e a6 ∧ «sem:UC1_10.7» e a7

/-- What a performance `a` of `UC1_11.1`:  `assign display_message.itm.value := iPCA_Types::Message::Press_start_to_begin_pr` does. -/
def «sem:UC1_11.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_11.1/W» e) (birth a) → («UC1_11.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_11.2`:  `send display_message.itm via display_message` does. -/
def «sem:UC1_11.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_11.1/Q» e) (birth a) → («UC1_11.1/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `UC1_11.3`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_11.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_11.3/W» e) (birth a) → («UC1_11.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_11.4`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_11.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_11.3/Q» e) (birth a) → («UC1_11.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_11`:  `first start; then assign display_message.itm.value := iPCA_Types::Message::Press` does. -/
def «sem:UC1_11» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («UC1_11.1/W» e) a a1 ∧ Carry («UC1_11.1/Q» e) a1 a2 ∧ Carry («UC1_11.1/Q» e) a2 a3 ∧ Carry («UC1_11.3/Q» e) a3 a4 ∧ CarryDone (M_UC1_10_display_insert_vial e) a4 a ∧
    «sem:UC1_11.1» e a1 ∧ «sem:UC1_11.2» e a2 ∧ «sem:UC1_11.3» e a3 ∧ «sem:UC1_11.4» e a4

/-- What a performance `a` of `UC1_12.1`:  `accept AadlEvent via start_button_pressed` does. -/
def «sem:UC1_12.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_12.1/Q» e) (birth a) → («UC1_12.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_12.2`:  `assign display_message.itm.value := iPCA_Types::Message::Press_stop_to_end_primi` does. -/
def «sem:UC1_12.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_12.2/W» e) (birth a) → («UC1_12.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_12.3`:  `send display_message.itm via display_message` does. -/
def «sem:UC1_12.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_12.2/Q» e) (birth a) → («UC1_12.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `UC1_12.4`:  `send new AadlEvent() via begin_priming` does. -/
def «sem:UC1_12.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_12.2/Q» e) (birth a) → («UC1_12.2/Q» e) (effectiveEnd a)) ∧ Occurs e.begin_priming (effectiveEnd a)

/-- What a performance `a` of `UC1_12.5`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_12.5» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_12.5/W» e) (birth a) → («UC1_12.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_12.6`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_12.6» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_12.5/Q» e) (birth a) → («UC1_12.5/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_12`:  `first start; then accept AadlEvent via start_button_pressed { @Assert{k=AssertKi` does. -/
def «sem:UC1_12» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («UC1_12.1/Q» e) a a1 ∧ Carry («UC1_12.1/Q» e) a1 a2 ∧ Carry («UC1_12.2/Q» e) a2 a3 ∧ Carry («UC1_12.2/Q» e) a3 a4 ∧ Carry («UC1_12.2/Q» e) a4 a5 ∧ Carry («UC1_12.5/Q» e) a5 a6 ∧ CarryDone (M_UC1_10_display_insert_vial e) a6 a ∧
    «sem:UC1_12.1» e a1 ∧ «sem:UC1_12.2» e a2 ∧ «sem:UC1_12.3» e a3 ∧ «sem:UC1_12.4» e a4 ∧ «sem:UC1_12.5» e a5 ∧ «sem:UC1_12.6» e a6

/-- What a performance `a` of `UC1_13.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:UC1_13.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_13.1/Q» e) (birth a) → («UC1_13.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_13.2`:  `assign display_message.itm.value := iPCA_Types::Message::Insert_Needle_Then_Pres` does. -/
def «sem:UC1_13.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_13.2/W» e) (birth a) → («UC1_13.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_13.3`:  `send display_message.itm via display_message` does. -/
def «sem:UC1_13.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_13.2/Q» e) (birth a) → («UC1_13.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `UC1_13.4`:  `send new AadlEvent() via end_priming` does. -/
def «sem:UC1_13.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_13.2/Q» e) (birth a) → («UC1_13.2/Q» e) (effectiveEnd a)) ∧ Occurs e.end_priming (effectiveEnd a)

/-- What a performance `a` of `UC1_13.5`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_13.5» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_13.5/W» e) (birth a) → («UC1_13.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_13.6`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_13.6» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_13.5/Q» e) (birth a) → («UC1_13.5/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_13`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:UC1_13» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («UC1_13.1/Q» e) a a1 ∧ Carry («UC1_13.1/Q» e) a1 a2 ∧ Carry («UC1_13.2/Q» e) a2 a3 ∧ Carry («UC1_13.2/Q» e) a3 a4 ∧ Carry («UC1_13.2/Q» e) a4 a5 ∧ Carry («UC1_13.5/Q» e) a5 a6 ∧ CarryDone (M_UC1_10_display_insert_vial e) a6 a ∧
    «sem:UC1_13.1» e a1 ∧ «sem:UC1_13.2» e a2 ∧ «sem:UC1_13.3» e a3 ∧ «sem:UC1_13.4» e a4 ∧ «sem:UC1_13.5» e a5 ∧ «sem:UC1_13.6» e a6

/-- What a performance `a` of `EC6.1`:  `assign display_message.itm.value := iPCA_Types::Message::Priming_Failure` does. -/
def «sem:EC6.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC6.1/W» e) (birth a) → («EC6.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC6.2`:  `send display_message.itm via display_message` does. -/
def «sem:EC6.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC6.1/Q» e) (birth a) → («EC6.1/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `EC6.3`:  `send new AadlEvent() via end_priming` does. -/
def «sem:EC6.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC6.1/Q» e) (birth a) → («EC6.1/Q» e) (effectiveEnd a)) ∧ Occurs e.end_priming (effectiveEnd a)

/-- What a performance `a` of `EC6.4`:  `send new AadlEvent() via priming_failure` does. -/
def «sem:EC6.4» (e : Env) (a : Occurrence) : Prop :=
  ((«EC6.1/Q» e) (birth a) → («EC6.1/Q» e) (effectiveEnd a)) ∧ Occurs e.priming_failure (effectiveEnd a)

/-- What a performance `a` of `EC6.5`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC6.5» (e : Env) (a : Occurrence) : Prop :=
  ((«EC6.5/W» e) (birth a) → («EC6.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC6.6`:  `send log_event.itm via log_event` does. -/
def «sem:EC6.6» (e : Env) (a : Occurrence) : Prop :=
  ((«EC6.5/Q» e) (birth a) → («EC6.5/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC6`:  `first start; then assign display_message.itm.value := iPCA_Types::Message::Primi` does. -/
def «sem:EC6» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («EC6.1/W» e) a a1 ∧ Carry («EC6.1/Q» e) a1 a2 ∧ Carry («EC6.1/Q» e) a2 a3 ∧ Carry («EC6.1/Q» e) a3 a4 ∧ Carry («EC6.1/Q» e) a4 a5 ∧ Carry («EC6.5/Q» e) a5 a6 ∧ CarryDone (fun _ => True) a6 a ∧
    «sem:EC6.1» e a1 ∧ «sem:EC6.2» e a2 ∧ «sem:EC6.3» e a3 ∧ «sem:EC6.4» e a4 ∧ «sem:EC6.5» e a5 ∧ «sem:EC6.6» e a6

/-- What a performance `a` of `EC6a_stop_button_pressed.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:EC6a_stop_button_pressed.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC6a_stop_button_pressed.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC6a_stop_button_pressed.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17a_stop_button_pressed.2/W» e) (birth a) → («EC17a_stop_button_pressed.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC6a_stop_button_pressed.3`:  `send log_event.itm via log_event` does. -/
def «sem:EC6a_stop_button_pressed.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC17a_stop_button_pressed.2/Q» e) (birth a) → («EC17a_stop_button_pressed.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC6a_stop_button_pressed`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:EC6a_stop_button_pressed» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («UC1_2.1/Q» e) a a1 ∧ Carry («UC1_2.1/Q» e) a1 a2 ∧ Carry («EC17a_stop_button_pressed.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC6a_stop_button_pressed.1» e a1 ∧ «sem:EC6a_stop_button_pressed.2» e a2 ∧ «sem:EC6a_stop_button_pressed.3» e a3

/-- What a performance `a` of `EC6a_timeout.1`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC6a_timeout.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4a.3/W» e) (birth a) → («EC4a.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC6a_timeout.2`:  `send log_event.itm via log_event` does. -/
def «sem:EC6a_timeout.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC4a.3/Q» e) (birth a) → («EC4a.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC6a_timeout`:  `first start; then assign log_event.itm.value := new iPCA_Types::EventRecord( sec` does. -/
def «sem:EC6a_timeout» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («EC4a.3/W» e) a a1 ∧ Carry («EC4a.3/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:EC6a_timeout.1» e a1 ∧ «sem:EC6a_timeout.2» e a2

/-- What a performance `a` of `UC1_15.1`:  `accept AadlEvent via start_button_pressed` does. -/
def «sem:UC1_15.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_12.1/Q» e) (birth a) → («UC1_12.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_15.2`:  `send new AadlEvent() via begin_infusion` does. -/
def «sem:UC1_15.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_12.1/Q» e) (birth a) → («UC1_12.1/Q» e) (effectiveEnd a)) ∧ Occurs e.begin_infusion (effectiveEnd a)

/-- What a performance `a` of `UC1_15.3`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_15.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_15.3/W» e) (birth a) → («UC1_15.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_15.4`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_15.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_15.3/Q» e) (birth a) → («UC1_15.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_15`:  `first start; then accept AadlEvent via start_button_pressed { @Assert{k=AssertKi` does. -/
def «sem:UC1_15» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («UC1_12.1/Q» e) a a1 ∧ Carry («UC1_12.1/Q» e) a1 a2 ∧ Carry («UC1_12.1/Q» e) a2 a3 ∧ Carry («UC1_15.3/Q» e) a3 a4 ∧ CarryDone (M_UC1_10_display_insert_vial e) a4 a ∧
    «sem:UC1_15.1» e a1 ∧ «sem:UC1_15.2» e a2 ∧ «sem:UC1_15.3» e a3 ∧ «sem:UC1_15.4» e a4

/-- What a performance `a` of `EC24_wristband_pause.1`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC24_wristband_pause.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_wristband_pause.1/W» e) (birth a) → («EC24_wristband_pause.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_wristband_pause.2`:  `send log_event.itm via log_event` does. -/
def «sem:EC24_wristband_pause.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_wristband_pause.1/Q» e) (birth a) → («EC24_wristband_pause.1/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC24_wristband_pause.3`:  `send new AadlEvent() via long_pause` does. -/
def «sem:EC24_wristband_pause.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_wristband_pause.1/Q» e) (birth a) → («EC24_wristband_pause.1/Q» e) (effectiveEnd a)) ∧ Occurs e.long_pause (effectiveEnd a)

/-- What a performance `a` of `EC24_wristband_pause`:  `first start; then assign log_event.itm.value := new iPCA_Types::EventRecord( sec` does. -/
def «sem:EC24_wristband_pause» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC24_wristband_pause.1/W» e) a a1 ∧ Carry («EC24_wristband_pause.1/Q» e) a1 a2 ∧ Carry («EC24_wristband_pause.1/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC24_wristband_pause.1» e a1 ∧ «sem:EC24_wristband_pause.2» e a2 ∧ «sem:EC24_wristband_pause.3» e a3

/-- What a performance `a` of `EC24_wristband_resume.1`:  `accept AadlEvent via authentication_pass` does. -/
def «sem:EC24_wristband_resume.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_4.1/Q» e) (birth a) → («UC1_4.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_wristband_resume.2`:  `assign display_message.itm.value := iPCA_Types::Message::Scan_Wristband` does. -/
def «sem:EC24_wristband_resume.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_4.2/W» e) (birth a) → («UC1_4.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_wristband_resume.3`:  `send display_message.itm via display_message` does. -/
def «sem:EC24_wristband_resume.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_4.2/Q» e) (birth a) → («UC1_4.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `EC24_wristband_resume.4`:  `send new AadlEvent() via do_scan` does. -/
def «sem:EC24_wristband_resume.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_4.2/Q» e) (birth a) → («UC1_4.2/Q» e) (effectiveEnd a)) ∧ Occurs e.do_scan (effectiveEnd a)

/-- What a performance `a` of `EC24_wristband_resume.5`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC24_wristband_resume.5» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_wristband_resume.5/W» e) (birth a) → («EC24_wristband_resume.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_wristband_resume.6`:  `send log_event.itm via log_event` does. -/
def «sem:EC24_wristband_resume.6» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_wristband_resume.5/Q» e) (birth a) → («EC24_wristband_resume.5/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC24_wristband_resume`:  `first start; then accept AadlEvent via authentication_pass { @Assert{k=AssertKin` does. -/
def «sem:EC24_wristband_resume» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («UC1_4.1/Q» e) a a1 ∧ Carry («UC1_4.1/Q» e) a1 a2 ∧ Carry («UC1_4.2/Q» e) a2 a3 ∧ Carry («UC1_4.2/Q» e) a3 a4 ∧ Carry («UC1_4.2/Q» e) a4 a5 ∧ Carry («EC24_wristband_resume.5/Q» e) a5 a6 ∧ CarryDone (fun _ => True) a6 a ∧
    «sem:EC24_wristband_resume.1» e a1 ∧ «sem:EC24_wristband_resume.2» e a2 ∧ «sem:EC24_wristband_resume.3» e a3 ∧ «sem:EC24_wristband_resume.4» e a4 ∧ «sem:EC24_wristband_resume.5» e a5 ∧ «sem:EC24_wristband_resume.6» e a6

/-- What a performance `a` of `EC24_wristband_scan`:  `first start; then accept AadlEvent via scan_done; then done;` does. -/
def «sem:EC24_wristband_scan» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `EC24_wristband_fail`:  `first start; then accept AadlEvent via authentication_fail; then done;` does. -/
def «sem:EC24_wristband_fail» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `EC24_label_pause.1`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC24_label_pause.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_wristband_pause.1/W» e) (birth a) → («EC24_wristband_pause.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_label_pause.2`:  `send log_event.itm via log_event` does. -/
def «sem:EC24_label_pause.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_wristband_pause.1/Q» e) (birth a) → («EC24_wristband_pause.1/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC24_label_pause.3`:  `send new AadlEvent() via long_pause` does. -/
def «sem:EC24_label_pause.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_wristband_pause.1/Q» e) (birth a) → («EC24_wristband_pause.1/Q» e) (effectiveEnd a)) ∧ Occurs e.long_pause (effectiveEnd a)

/-- What a performance `a` of `EC24_label_pause`:  `first start; then assign log_event.itm.value := new iPCA_Types::EventRecord( sec` does. -/
def «sem:EC24_label_pause» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC24_wristband_pause.1/W» e) a a1 ∧ Carry («EC24_wristband_pause.1/Q» e) a1 a2 ∧ Carry («EC24_wristband_pause.1/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC24_label_pause.1» e a1 ∧ «sem:EC24_label_pause.2» e a2 ∧ «sem:EC24_label_pause.3» e a3

/-- What a performance `a` of `EC24_label_resume.1`:  `accept AadlEvent via authentication_pass` does. -/
def «sem:EC24_label_resume.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_4.1/Q» e) (birth a) → («UC1_4.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_label_resume.2`:  `assign display_message.itm.value := iPCA_Types::Message::Scan_Rx` does. -/
def «sem:EC24_label_resume.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_6.2/W» e) (birth a) → («UC1_6.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_label_resume.3`:  `send display_message.itm via display_message` does. -/
def «sem:EC24_label_resume.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_6.2/Q» e) (birth a) → («UC1_6.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `EC24_label_resume.4`:  `send new AadlEvent() via do_scan` does. -/
def «sem:EC24_label_resume.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_6.2/Q» e) (birth a) → («UC1_6.2/Q» e) (effectiveEnd a)) ∧ Occurs e.do_scan (effectiveEnd a)

/-- What a performance `a` of `EC24_label_resume.5`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC24_label_resume.5» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_wristband_resume.5/W» e) (birth a) → («EC24_wristband_resume.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_label_resume.6`:  `send log_event.itm via log_event` does. -/
def «sem:EC24_label_resume.6» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_wristband_resume.5/Q» e) (birth a) → («EC24_wristband_resume.5/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC24_label_resume`:  `first start; then accept AadlEvent via authentication_pass { @Assert{k=AssertKin` does. -/
def «sem:EC24_label_resume» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («UC1_4.1/Q» e) a a1 ∧ Carry («UC1_4.1/Q» e) a1 a2 ∧ Carry («UC1_6.2/Q» e) a2 a3 ∧ Carry («UC1_6.2/Q» e) a3 a4 ∧ Carry («UC1_6.2/Q» e) a4 a5 ∧ Carry («EC24_wristband_resume.5/Q» e) a5 a6 ∧ CarryDone (fun _ => True) a6 a ∧
    «sem:EC24_label_resume.1» e a1 ∧ «sem:EC24_label_resume.2» e a2 ∧ «sem:EC24_label_resume.3» e a3 ∧ «sem:EC24_label_resume.4» e a4 ∧ «sem:EC24_label_resume.5» e a5 ∧ «sem:EC24_label_resume.6» e a6

/-- What a performance `a` of `EC24_label_scan`:  `first start; then accept AadlEvent via scan_done; then done;` does. -/
def «sem:EC24_label_scan» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `EC24_label_fail`:  `first start; then accept AadlEvent via authentication_fail; then done;` does. -/
def «sem:EC24_label_fail» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `EC24_check_pause.1`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC24_check_pause.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_wristband_pause.1/W» e) (birth a) → («EC24_wristband_pause.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_check_pause.2`:  `send log_event.itm via log_event` does. -/
def «sem:EC24_check_pause.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_wristband_pause.1/Q» e) (birth a) → («EC24_wristband_pause.1/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC24_check_pause.3`:  `send new AadlEvent() via long_pause` does. -/
def «sem:EC24_check_pause.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_wristband_pause.1/Q» e) (birth a) → («EC24_wristband_pause.1/Q» e) (effectiveEnd a)) ∧ Occurs e.long_pause (effectiveEnd a)

/-- What a performance `a` of `EC24_check_pause`:  `first start; then assign log_event.itm.value := new iPCA_Types::EventRecord( sec` does. -/
def «sem:EC24_check_pause» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC24_wristband_pause.1/W» e) a a1 ∧ Carry («EC24_wristband_pause.1/Q» e) a1 a2 ∧ Carry («EC24_wristband_pause.1/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC24_check_pause.1» e a1 ∧ «sem:EC24_check_pause.2» e a2 ∧ «sem:EC24_check_pause.3» e a3

/-- What a performance `a` of `EC24_check_resume.1`:  `accept AadlEvent via authentication_pass` does. -/
def «sem:EC24_check_resume.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_4.1/Q» e) (birth a) → («UC1_4.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_check_resume.2`:  `send new AadlEvent() via check_prescription` does. -/
def «sem:EC24_check_resume.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_4.1/Q» e) (birth a) → («UC1_4.1/Q» e) (effectiveEnd a)) ∧ Occurs e.check_prescription (effectiveEnd a)

/-- What a performance `a` of `EC24_check_resume.3`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC24_check_resume.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_wristband_resume.5/W» e) (birth a) → («EC24_wristband_resume.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_check_resume.4`:  `send log_event.itm via log_event` does. -/
def «sem:EC24_check_resume.4» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_wristband_resume.5/Q» e) (birth a) → («EC24_wristband_resume.5/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC24_check_resume`:  `first start; then accept AadlEvent via authentication_pass { @Assert{k=AssertKin` does. -/
def «sem:EC24_check_resume» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («UC1_4.1/Q» e) a a1 ∧ Carry («UC1_4.1/Q» e) a1 a2 ∧ Carry («UC1_4.1/Q» e) a2 a3 ∧ Carry («EC24_wristband_resume.5/Q» e) a3 a4 ∧ CarryDone (fun _ => True) a4 a ∧
    «sem:EC24_check_resume.1» e a1 ∧ «sem:EC24_check_resume.2» e a2 ∧ «sem:EC24_check_resume.3» e a3 ∧ «sem:EC24_check_resume.4» e a4

/-- What a performance `a` of `EC24_vial_pause.1`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC24_vial_pause.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_vial_pause.1/W» e) (birth a) → («EC24_vial_pause.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_vial_pause.2`:  `send log_event.itm via log_event` does. -/
def «sem:EC24_vial_pause.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_vial_pause.1/Q» e) (birth a) → («EC24_vial_pause.1/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC24_vial_pause.3`:  `send new AadlEvent() via long_pause` does. -/
def «sem:EC24_vial_pause.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_vial_pause.2/Q» e) (birth a) → («EC24_vial_pause.2/Q» e) (effectiveEnd a)) ∧ Occurs e.long_pause (effectiveEnd a)

/-- What a performance `a` of `EC24_vial_pause`:  `first start; then assign log_event.itm.value := new iPCA_Types::EventRecord( sec` does. -/
def «sem:EC24_vial_pause» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC24_vial_pause.1/W» e) a a1 ∧ Carry («EC24_vial_pause.1/Q» e) a1 a2 ∧ Carry («EC24_vial_pause.2/Q» e) a2 a3 ∧ CarryDone (M_UC1_10_display_insert_vial e) a3 a ∧
    «sem:EC24_vial_pause.1» e a1 ∧ «sem:EC24_vial_pause.2» e a2 ∧ «sem:EC24_vial_pause.3» e a3

/-- What a performance `a` of `EC24_vial_resume.1`:  `accept AadlEvent via authentication_pass` does. -/
def «sem:EC24_vial_resume.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_vial_resume.1/Q» e) (birth a) → («EC24_vial_resume.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_vial_resume.2`:  `assign display_message.itm.value := iPCA_Types::Message::Insert_Vial_Close_Door_` does. -/
def «sem:EC24_vial_resume.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_9c.2/W» e) (birth a) → («UC1_9c.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_vial_resume.3`:  `send display_message.itm via display_message` does. -/
def «sem:EC24_vial_resume.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_9c.2/Q» e) (birth a) → («UC1_9c.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `EC24_vial_resume.4`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC24_vial_resume.4» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_vial_resume.4/W» e) (birth a) → («EC24_vial_resume.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_vial_resume.5`:  `send log_event.itm via log_event` does. -/
def «sem:EC24_vial_resume.5» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_vial_resume.4/Q» e) (birth a) → («EC24_vial_resume.4/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC24_vial_resume`:  `first start; then accept AadlEvent via authentication_pass { @Assert{k=AssertKin` does. -/
def «sem:EC24_vial_resume» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 : Occurrence,
    CarryStart («EC24_vial_resume.1/Q» e) a a1 ∧ Carry («EC24_vial_resume.1/Q» e) a1 a2 ∧ Carry («UC1_9c.2/Q» e) a2 a3 ∧ Carry («UC1_9c.2/Q» e) a3 a4 ∧ Carry («EC24_vial_resume.4/Q» e) a4 a5 ∧ CarryDone (M_UC1_10_display_insert_vial e) a5 a ∧
    «sem:EC24_vial_resume.1» e a1 ∧ «sem:EC24_vial_resume.2» e a2 ∧ «sem:EC24_vial_resume.3» e a3 ∧ «sem:EC24_vial_resume.4» e a4 ∧ «sem:EC24_vial_resume.5» e a5

/-- What a performance `a` of `EC24_vial_door.1`:  `accept AadlEvent via door_closed` does. -/
def «sem:EC24_vial_door.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_10.1/Q» e) (birth a) → («UC1_10.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_vial_door`:  `first start; then accept AadlEvent via door_closed { @Assert{k=AssertKind::post;` does. -/
def «sem:EC24_vial_door» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («UC1_10.1/Q» e) a a1 ∧ CarryDone («UC1_10.1/Q» e) a1 a ∧
    «sem:EC24_vial_door.1» e a1

/-- What a performance `a` of `EC24_prime_pause.1`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC24_prime_pause.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_vial_pause.1/W» e) (birth a) → («EC24_vial_pause.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_prime_pause.2`:  `send log_event.itm via log_event` does. -/
def «sem:EC24_prime_pause.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_vial_pause.1/Q» e) (birth a) → («EC24_vial_pause.1/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC24_prime_pause.3`:  `send new AadlEvent() via long_pause` does. -/
def «sem:EC24_prime_pause.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_vial_pause.2/Q» e) (birth a) → («EC24_vial_pause.2/Q» e) (effectiveEnd a)) ∧ Occurs e.long_pause (effectiveEnd a)

/-- What a performance `a` of `EC24_prime_pause`:  `first start; then assign log_event.itm.value := new iPCA_Types::EventRecord( sec` does. -/
def «sem:EC24_prime_pause» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC24_vial_pause.1/W» e) a a1 ∧ Carry («EC24_vial_pause.1/Q» e) a1 a2 ∧ Carry («EC24_vial_pause.2/Q» e) a2 a3 ∧ CarryDone (M_UC1_10_display_insert_vial e) a3 a ∧
    «sem:EC24_prime_pause.1» e a1 ∧ «sem:EC24_prime_pause.2» e a2 ∧ «sem:EC24_prime_pause.3» e a3

/-- What a performance `a` of `EC24_prime_resume.1`:  `accept AadlEvent via authentication_pass` does. -/
def «sem:EC24_prime_resume.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_vial_resume.1/Q» e) (birth a) → («EC24_vial_resume.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_prime_resume.2`:  `assign display_message.itm.value := iPCA_Types::Message::Press_start_to_begin_pr` does. -/
def «sem:EC24_prime_resume.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_11.1/W» e) (birth a) → («UC1_11.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_prime_resume.3`:  `send display_message.itm via display_message` does. -/
def «sem:EC24_prime_resume.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_11.1/Q» e) (birth a) → («UC1_11.1/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `EC24_prime_resume.4`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC24_prime_resume.4» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_vial_resume.4/W» e) (birth a) → («EC24_vial_resume.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_prime_resume.5`:  `send log_event.itm via log_event` does. -/
def «sem:EC24_prime_resume.5» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_vial_resume.4/Q» e) (birth a) → («EC24_vial_resume.4/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC24_prime_resume`:  `first start; then accept AadlEvent via authentication_pass { @Assert{k=AssertKin` does. -/
def «sem:EC24_prime_resume» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 : Occurrence,
    CarryStart («EC24_vial_resume.1/Q» e) a a1 ∧ Carry («EC24_vial_resume.1/Q» e) a1 a2 ∧ Carry («UC1_11.1/Q» e) a2 a3 ∧ Carry («UC1_11.1/Q» e) a3 a4 ∧ Carry («EC24_vial_resume.4/Q» e) a4 a5 ∧ CarryDone (M_UC1_10_display_insert_vial e) a5 a ∧
    «sem:EC24_prime_resume.1» e a1 ∧ «sem:EC24_prime_resume.2» e a2 ∧ «sem:EC24_prime_resume.3» e a3 ∧ «sem:EC24_prime_resume.4» e a4 ∧ «sem:EC24_prime_resume.5» e a5

/-- What a performance `a` of `EC24_prime_start.1`:  `accept AadlEvent via start_button_pressed` does. -/
def «sem:EC24_prime_start.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_12.1/Q» e) (birth a) → («UC1_12.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_prime_start`:  `first start; then accept AadlEvent via start_button_pressed { @Assert{k=AssertKi` does. -/
def «sem:EC24_prime_start» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («UC1_12.1/Q» e) a a1 ∧ CarryDone («UC1_12.1/Q» e) a1 a ∧
    «sem:EC24_prime_start.1» e a1

/-- What a performance `a` of `EC24_needle_pause.1`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC24_needle_pause.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_vial_pause.1/W» e) (birth a) → («EC24_vial_pause.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_needle_pause.2`:  `send log_event.itm via log_event` does. -/
def «sem:EC24_needle_pause.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_vial_pause.1/Q» e) (birth a) → («EC24_vial_pause.1/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC24_needle_pause.3`:  `send new AadlEvent() via long_pause` does. -/
def «sem:EC24_needle_pause.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_vial_pause.2/Q» e) (birth a) → («EC24_vial_pause.2/Q» e) (effectiveEnd a)) ∧ Occurs e.long_pause (effectiveEnd a)

/-- What a performance `a` of `EC24_needle_pause`:  `first start; then assign log_event.itm.value := new iPCA_Types::EventRecord( sec` does. -/
def «sem:EC24_needle_pause» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC24_vial_pause.1/W» e) a a1 ∧ Carry («EC24_vial_pause.1/Q» e) a1 a2 ∧ Carry («EC24_vial_pause.2/Q» e) a2 a3 ∧ CarryDone (M_UC1_10_display_insert_vial e) a3 a ∧
    «sem:EC24_needle_pause.1» e a1 ∧ «sem:EC24_needle_pause.2» e a2 ∧ «sem:EC24_needle_pause.3» e a3

/-- What a performance `a` of `EC24_needle_resume.1`:  `accept AadlEvent via authentication_pass` does. -/
def «sem:EC24_needle_resume.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_vial_resume.1/Q» e) (birth a) → («EC24_vial_resume.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_needle_resume.2`:  `assign display_message.itm.value := iPCA_Types::Message::Insert_Needle_Then_Pres` does. -/
def «sem:EC24_needle_resume.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_13.2/W» e) (birth a) → («UC1_13.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_needle_resume.3`:  `send display_message.itm via display_message` does. -/
def «sem:EC24_needle_resume.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_13.2/Q» e) (birth a) → («UC1_13.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `EC24_needle_resume.4`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC24_needle_resume.4» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_vial_resume.4/W» e) (birth a) → («EC24_vial_resume.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_needle_resume.5`:  `send log_event.itm via log_event` does. -/
def «sem:EC24_needle_resume.5» (e : Env) (a : Occurrence) : Prop :=
  ((«EC24_vial_resume.4/Q» e) (birth a) → («EC24_vial_resume.4/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC24_needle_resume`:  `first start; then accept AadlEvent via authentication_pass { @Assert{k=AssertKin` does. -/
def «sem:EC24_needle_resume» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 : Occurrence,
    CarryStart («EC24_vial_resume.1/Q» e) a a1 ∧ Carry («EC24_vial_resume.1/Q» e) a1 a2 ∧ Carry («UC1_13.2/Q» e) a2 a3 ∧ Carry («UC1_13.2/Q» e) a3 a4 ∧ Carry («EC24_vial_resume.4/Q» e) a4 a5 ∧ CarryDone (M_UC1_10_display_insert_vial e) a5 a ∧
    «sem:EC24_needle_resume.1» e a1 ∧ «sem:EC24_needle_resume.2» e a2 ∧ «sem:EC24_needle_resume.3» e a3 ∧ «sem:EC24_needle_resume.4» e a4 ∧ «sem:EC24_needle_resume.5» e a5

/-- What a performance `a` of `EC24_needle_start.1`:  `accept AadlEvent via start_button_pressed` does. -/
def «sem:EC24_needle_start.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_12.1/Q» e) (birth a) → («UC1_12.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_needle_start`:  `first start; then accept AadlEvent via start_button_pressed { @Assert{k=AssertKi` does. -/
def «sem:EC24_needle_start» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («UC1_12.1/Q» e) a a1 ∧ CarryDone («UC1_12.1/Q» e) a1 a ∧
    «sem:EC24_needle_start.1» e a1

/-- What a performance `a` of `EC24_check_okay.1`:  `accept AadlEvent via prescription_okay` does. -/
def «sem:EC24_check_okay.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_9c.1/Q» e) (birth a) → («UC1_9c.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_check_okay.2`:  `send new AadlEvent() via begin_infusion` does. -/
def «sem:EC24_check_okay.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_9c.1/Q» e) (birth a) → («UC1_9c.1/Q» e) (effectiveEnd a)) ∧ Occurs e.begin_infusion (effectiveEnd a)

/-- What a performance `a` of `EC24_check_okay.3`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC24_check_okay.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_9c.5/W» e) (birth a) → («UC1_9c.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC24_check_okay.4`:  `send log_event.itm via log_event` does. -/
def «sem:EC24_check_okay.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_9c.5/Q» e) (birth a) → («UC1_9c.5/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC24_check_okay`:  `first start; then accept AadlEvent via prescription_okay { @Assert{k=AssertKind:` does. -/
def «sem:EC24_check_okay» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («UC1_9c.1/Q» e) a a1 ∧ Carry («UC1_9c.1/Q» e) a1 a2 ∧ Carry («UC1_9c.1/Q» e) a2 a3 ∧ Carry («UC1_9c.5/Q» e) a3 a4 ∧ CarryDone (M_UC1_10_display_insert_vial e) a4 a ∧
    «sem:EC24_check_okay.1» e a1 ∧ «sem:EC24_check_okay.2» e a2 ∧ «sem:EC24_check_okay.3» e a3 ∧ «sem:EC24_check_okay.4» e a4

/-- What a performance `a` of `UC1_16.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:UC1_16.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_13.1/Q» e) (birth a) → («UC1_13.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_16.2`:  `send new AadlEvent() via halt_infusion` does. -/
def «sem:UC1_16.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_13.1/Q» e) (birth a) → («UC1_13.1/Q» e) (effectiveEnd a)) ∧ Occurs e.halt_infusion (effectiveEnd a)

/-- What a performance `a` of `UC1_16.3`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_16.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_16.3/W» e) (birth a) → («UC1_16.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_16.4`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_16.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_16.3/Q» e) (birth a) → («UC1_16.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_16`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:UC1_16» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («UC1_13.1/Q» e) a a1 ∧ Carry («UC1_13.1/Q» e) a1 a2 ∧ Carry («UC1_13.1/Q» e) a2 a3 ∧ Carry («UC1_16.3/Q» e) a3 a4 ∧ CarryDone (M_UC1_10_display_insert_vial e) a4 a ∧
    «sem:UC1_16.1» e a1 ∧ «sem:UC1_16.2» e a2 ∧ «sem:UC1_16.3» e a3 ∧ «sem:UC1_16.4» e a4

/-- What a performance `a` of `UC7.1`:  `accept AadlEvent via start_button_pressed` does. -/
def «sem:UC7.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_12.1/Q» e) (birth a) → («UC1_12.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC7.2`:  `send new AadlEvent() via begin_infusion` does. -/
def «sem:UC7.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_12.1/Q» e) (birth a) → («UC1_12.1/Q» e) (effectiveEnd a)) ∧ Occurs e.begin_infusion (effectiveEnd a)

/-- What a performance `a` of `UC7.3`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC7.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC7.3/W» e) (birth a) → («UC7.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC7.4`:  `send log_event.itm via log_event` does. -/
def «sem:UC7.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC7.3/Q» e) (birth a) → («UC7.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC7`:  `first start; then accept AadlEvent via start_button_pressed { @Assert{k=AssertKi` does. -/
def «sem:UC7» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («UC1_12.1/Q» e) a a1 ∧ Carry («UC1_12.1/Q» e) a1 a2 ∧ Carry («UC1_12.1/Q» e) a2 a3 ∧ Carry («UC7.3/Q» e) a3 a4 ∧ CarryDone (M_UC1_10_display_insert_vial e) a4 a ∧
    «sem:UC7.1» e a1 ∧ «sem:UC7.2» e a2 ∧ «sem:UC7.3» e a3 ∧ «sem:UC7.4» e a4

/-- What a performance `a` of `UC5.1`:  `accept AadlEvent via start_button_pressed` does. -/
def «sem:UC5.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_12.1/Q» e) (birth a) → («UC1_12.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC5.2`:  `send new AadlEvent() via begin_infusion` does. -/
def «sem:UC5.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_12.1/Q» e) (birth a) → («UC1_12.1/Q» e) (effectiveEnd a)) ∧ Occurs e.begin_infusion (effectiveEnd a)

/-- What a performance `a` of `UC5.3`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC5.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC5.3/W» e) (birth a) → («UC5.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC5.4`:  `send log_event.itm via log_event` does. -/
def «sem:UC5.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC5.3/Q» e) (birth a) → («UC5.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC5`:  `first start; then accept AadlEvent via start_button_pressed { @Assert{k=AssertKi` does. -/
def «sem:UC5» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («UC1_12.1/Q» e) a a1 ∧ Carry («UC1_12.1/Q» e) a1 a2 ∧ Carry («UC1_12.1/Q» e) a2 a3 ∧ Carry («UC5.3/Q» e) a3 a4 ∧ CarryDone (M_UC1_10_display_insert_vial e) a4 a ∧
    «sem:UC5.1» e a1 ∧ «sem:UC5.2» e a2 ∧ «sem:UC5.3» e a3 ∧ «sem:UC5.4» e a4

/-- What a performance `a` of `EC20.1`:  `accept AadlEvent via low_reservoir` does. -/
def «sem:EC20.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC20.1/Q» e) (birth a) → («EC20.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC20.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC20.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC20.2/W» e) (birth a) → («EC20.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC20.3`:  `send log_event.itm via log_event` does. -/
def «sem:EC20.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC20.2/Q» e) (birth a) → («EC20.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC20`:  `first start; then accept AadlEvent via low_reservoir { @Assert{k=AssertKind::pos` does. -/
def «sem:EC20» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC20.1/Q» e) a a1 ∧ Carry («EC20.1/Q» e) a1 a2 ∧ Carry («EC20.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC20.1» e a1 ∧ «sem:EC20.2» e a2 ∧ «sem:EC20.3» e a3

/-- What a performance `a` of `EC21.1`:  `accept AadlEvent via empty_reservoir` does. -/
def «sem:EC21.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC21.1/Q» e) (birth a) → («EC21.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC21.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC21.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC21.2/W» e) (birth a) → («EC21.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC21.3`:  `send log_event.itm via log_event` does. -/
def «sem:EC21.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC21.2/Q» e) (birth a) → («EC21.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC21`:  `first start; then accept AadlEvent via empty_reservoir { @Assert{k=AssertKind::p` does. -/
def «sem:EC21» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC21.1/Q» e) a a1 ∧ Carry («EC21.1/Q» e) a1 a2 ∧ Carry («EC21.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC21.1» e a1 ∧ «sem:EC21.2» e a2 ∧ «sem:EC21.3» e a3

/-- What a performance `a` of `EC13.1`:  `accept AadlEvent via at_max_drug_per_hour` does. -/
def «sem:EC13.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13.1/Q» e) (birth a) → («EC13.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC13.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC13.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13.2/W» e) (birth a) → («EC13.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC13.3`:  `send log_event.itm via log_event` does. -/
def «sem:EC13.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13.2/Q» e) (birth a) → («EC13.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC13`:  `first start; then accept AadlEvent via at_max_drug_per_hour { @Assert{k=AssertKi` does. -/
def «sem:EC13» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC13.1/Q» e) a a1 ∧ Carry («EC13.1/Q» e) a1 a2 ∧ Carry («EC13.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC13.1» e a1 ∧ «sem:EC13.2» e a2 ∧ «sem:EC13.3» e a3

/-- What a performance `a` of `EC13_stop.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:EC13_stop.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC13_stop.2`:  `send new AadlEvent() via halt_infusion` does. -/
def «sem:EC13_stop.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.halt_infusion (effectiveEnd a)

/-- What a performance `a` of `EC13_stop.3`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC13_stop.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_stop.3/W» e) (birth a) → («EC13_stop.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC13_stop.4`:  `send log_event.itm via log_event` does. -/
def «sem:EC13_stop.4» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_stop.3/Q» e) (birth a) → («EC13_stop.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC13_stop`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:EC13_stop» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («UC1_2.1/Q» e) a a1 ∧ Carry («UC1_2.1/Q» e) a1 a2 ∧ Carry («UC1_2.1/Q» e) a2 a3 ∧ Carry («EC13_stop.3/Q» e) a3 a4 ∧ CarryDone (fun _ => True) a4 a ∧
    «sem:EC13_stop.1» e a1 ∧ «sem:EC13_stop.2» e a2 ∧ «sem:EC13_stop.3» e a3 ∧ «sem:EC13_stop.4» e a4

/-- What a performance `a` of `EC13_start.1`:  `accept AadlEvent via start_button_pressed` does. -/
def «sem:EC13_start.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_start.1/Q» e) (birth a) → («EC13_start.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC13_start.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC13_start.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_start.2/W» e) (birth a) → («EC13_start.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC13_start.3`:  `send log_event.itm via log_event` does. -/
def «sem:EC13_start.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_start.2/Q» e) (birth a) → («EC13_start.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC13_start`:  `first start; then accept AadlEvent via start_button_pressed { @Assert{k=AssertKi` does. -/
def «sem:EC13_start» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC13_start.1/Q» e) a a1 ∧ Carry («EC13_start.1/Q» e) a1 a2 ∧ Carry («EC13_start.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC13_start.1» e a1 ∧ «sem:EC13_start.2» e a2 ∧ «sem:EC13_start.3» e a3

/-- What a performance `a` of `EC13_low.1`:  `accept AadlEvent via low_reservoir` does. -/
def «sem:EC13_low.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC20.1/Q» e) (birth a) → («EC20.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC13_low.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC13_low.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC20.2/W» e) (birth a) → («EC20.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC13_low.3`:  `send log_event.itm via log_event` does. -/
def «sem:EC13_low.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC20.2/Q» e) (birth a) → («EC20.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC13_low`:  `first start; then accept AadlEvent via low_reservoir { @Assert{k=AssertKind::pos` does. -/
def «sem:EC13_low» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC20.1/Q» e) a a1 ∧ Carry («EC20.1/Q» e) a1 a2 ∧ Carry («EC20.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC13_low.1» e a1 ∧ «sem:EC13_low.2» e a2 ∧ «sem:EC13_low.3» e a3

/-- What a performance `a` of `EC13_empty.1`:  `accept AadlEvent via empty_reservoir` does. -/
def «sem:EC13_empty.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC21.1/Q» e) (birth a) → («EC21.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC13_empty.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC13_empty.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC21.2/W» e) (birth a) → («EC21.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC13_empty.3`:  `send log_event.itm via log_event` does. -/
def «sem:EC13_empty.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC21.2/Q» e) (birth a) → («EC21.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC13_empty`:  `first start; then accept AadlEvent via empty_reservoir { @Assert{k=AssertKind::p` does. -/
def «sem:EC13_empty» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC21.1/Q» e) a a1 ∧ Carry («EC21.1/Q» e) a1 a2 ∧ Carry («EC21.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC13_empty.1» e a1 ∧ «sem:EC13_empty.2» e a2 ∧ «sem:EC13_empty.3» e a3

/-- What a performance `a` of `EC13_after_stop.1`:  `accept AadlEvent via at_max_drug_per_hour` does. -/
def «sem:EC13_after_stop.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13.1/Q» e) (birth a) → («EC13.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC13_after_stop.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC13_after_stop.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13.2/W» e) (birth a) → («EC13.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC13_after_stop.3`:  `send log_event.itm via log_event` does. -/
def «sem:EC13_after_stop.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13.2/Q» e) (birth a) → («EC13.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC13_after_stop`:  `first start; then accept AadlEvent via at_max_drug_per_hour { @Assert{k=AssertKi` does. -/
def «sem:EC13_after_stop» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC13.1/Q» e) a a1 ∧ Carry («EC13.1/Q» e) a1 a2 ∧ Carry («EC13.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC13_after_stop.1» e a1 ∧ «sem:EC13_after_stop.2» e a2 ∧ «sem:EC13_after_stop.3» e a3

/-- What a performance `a` of `EC13_halt.1`:  `accept AadlEvent via stop_pumping_completely` does. -/
def «sem:EC13_halt.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_halt.1/Q» e) (birth a) → («EC13_halt.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC13_halt.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC13_halt.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_halt.2/W» e) (birth a) → («EC13_halt.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC13_halt.3`:  `send log_event.itm via log_event` does. -/
def «sem:EC13_halt.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_halt.2/Q» e) (birth a) → («EC13_halt.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC13_halt`:  `first start; then accept AadlEvent via stop_pumping_completely { @Assert{k=Asser` does. -/
def «sem:EC13_halt» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC13_halt.1/Q» e) a a1 ∧ Carry («EC13_halt.1/Q» e) a1 a2 ∧ Carry («EC13_halt.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC13_halt.1» e a1 ∧ «sem:EC13_halt.2» e a2 ∧ «sem:EC13_halt.3» e a3

/-- What a performance `a` of `EC20_stop.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:EC20_stop.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC20_stop.2`:  `send new AadlEvent() via halt_infusion` does. -/
def «sem:EC20_stop.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.halt_infusion (effectiveEnd a)

/-- What a performance `a` of `EC20_stop.3`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC20_stop.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_stop.3/W» e) (birth a) → («EC13_stop.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC20_stop.4`:  `send log_event.itm via log_event` does. -/
def «sem:EC20_stop.4» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_stop.3/Q» e) (birth a) → («EC13_stop.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC20_stop`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:EC20_stop» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («UC1_2.1/Q» e) a a1 ∧ Carry («UC1_2.1/Q» e) a1 a2 ∧ Carry («UC1_2.1/Q» e) a2 a3 ∧ Carry («EC13_stop.3/Q» e) a3 a4 ∧ CarryDone (fun _ => True) a4 a ∧
    «sem:EC20_stop.1» e a1 ∧ «sem:EC20_stop.2» e a2 ∧ «sem:EC20_stop.3» e a3 ∧ «sem:EC20_stop.4» e a4

/-- What a performance `a` of `EC20_start.1`:  `accept AadlEvent via start_button_pressed` does. -/
def «sem:EC20_start.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_start.1/Q» e) (birth a) → («EC13_start.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC20_start.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC20_start.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_start.2/W» e) (birth a) → («EC13_start.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC20_start.3`:  `send log_event.itm via log_event` does. -/
def «sem:EC20_start.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_start.2/Q» e) (birth a) → («EC13_start.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC20_start`:  `first start; then accept AadlEvent via start_button_pressed { @Assert{k=AssertKi` does. -/
def «sem:EC20_start» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC13_start.1/Q» e) a a1 ∧ Carry («EC13_start.1/Q» e) a1 a2 ∧ Carry («EC13_start.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC20_start.1» e a1 ∧ «sem:EC20_start.2» e a2 ∧ «sem:EC20_start.3» e a3

/-- What a performance `a` of `EC20_empty.1`:  `accept AadlEvent via empty_reservoir` does. -/
def «sem:EC20_empty.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC21.1/Q» e) (birth a) → («EC21.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC20_empty.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC20_empty.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC21.2/W» e) (birth a) → («EC21.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC20_empty.3`:  `send log_event.itm via log_event` does. -/
def «sem:EC20_empty.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC21.2/Q» e) (birth a) → («EC21.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC20_empty`:  `first start; then accept AadlEvent via empty_reservoir { @Assert{k=AssertKind::p` does. -/
def «sem:EC20_empty» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC21.1/Q» e) a a1 ∧ Carry («EC21.1/Q» e) a1 a2 ∧ Carry («EC21.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC20_empty.1» e a1 ∧ «sem:EC20_empty.2» e a2 ∧ «sem:EC20_empty.3» e a3

/-- What a performance `a` of `EC20_halt.1`:  `accept AadlEvent via stop_pumping_completely` does. -/
def «sem:EC20_halt.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_halt.1/Q» e) (birth a) → («EC13_halt.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC20_halt.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:EC20_halt.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_halt.2/W» e) (birth a) → («EC13_halt.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `EC20_halt.3`:  `send log_event.itm via log_event` does. -/
def «sem:EC20_halt.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_halt.2/Q» e) (birth a) → («EC13_halt.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `EC20_halt`:  `first start; then accept AadlEvent via stop_pumping_completely { @Assert{k=Asser` does. -/
def «sem:EC20_halt» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC13_halt.1/Q» e) a a1 ∧ Carry («EC13_halt.1/Q» e) a1 a2 ∧ Carry («EC13_halt.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:EC20_halt.1» e a1 ∧ «sem:EC20_halt.2» e a2 ∧ «sem:EC20_halt.3» e a3

/-- What a performance `a` of `KVO.1`:  `accept AadlEvent via pump_at_KVO_rate` does. -/
def «sem:KVO.1» (e : Env) (a : Occurrence) : Prop :=
  ((«KVO.1/Q» e) (birth a) → («KVO.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `KVO.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:KVO.2» (e : Env) (a : Occurrence) : Prop :=
  ((«KVO.2/W» e) (birth a) → («KVO.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `KVO.3`:  `send log_event.itm via log_event` does. -/
def «sem:KVO.3» (e : Env) (a : Occurrence) : Prop :=
  ((«KVO.2/Q» e) (birth a) → («KVO.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `KVO`:  `first start; then accept AadlEvent via pump_at_KVO_rate { @Assert{k=AssertKind::` does. -/
def «sem:KVO» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («KVO.1/Q» e) a a1 ∧ Carry («KVO.1/Q» e) a1 a2 ∧ Carry («KVO.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:KVO.1» e a1 ∧ «sem:KVO.2» e a2 ∧ «sem:KVO.3» e a3

/-- What a performance `a` of `KVO_stop.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:KVO_stop.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `KVO_stop.2`:  `send new AadlEvent() via halt_infusion` does. -/
def «sem:KVO_stop.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a)) ∧ Occurs e.halt_infusion (effectiveEnd a)

/-- What a performance `a` of `KVO_stop.3`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:KVO_stop.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_stop.3/W» e) (birth a) → («EC13_stop.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `KVO_stop.4`:  `send log_event.itm via log_event` does. -/
def «sem:KVO_stop.4» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_stop.3/Q» e) (birth a) → («EC13_stop.3/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `KVO_stop`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:KVO_stop» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («UC1_2.1/Q» e) a a1 ∧ Carry («UC1_2.1/Q» e) a1 a2 ∧ Carry («UC1_2.1/Q» e) a2 a3 ∧ Carry («EC13_stop.3/Q» e) a3 a4 ∧ CarryDone (fun _ => True) a4 a ∧
    «sem:KVO_stop.1» e a1 ∧ «sem:KVO_stop.2» e a2 ∧ «sem:KVO_stop.3» e a3 ∧ «sem:KVO_stop.4» e a4

/-- What a performance `a` of `KVO_start.1`:  `accept AadlEvent via start_button_pressed` does. -/
def «sem:KVO_start.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_start.1/Q» e) (birth a) → («EC13_start.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `KVO_start.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:KVO_start.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_start.2/W» e) (birth a) → («EC13_start.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `KVO_start.3`:  `send log_event.itm via log_event` does. -/
def «sem:KVO_start.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_start.2/Q» e) (birth a) → («EC13_start.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `KVO_start`:  `first start; then accept AadlEvent via start_button_pressed { @Assert{k=AssertKi` does. -/
def «sem:KVO_start» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC13_start.1/Q» e) a a1 ∧ Carry («EC13_start.1/Q» e) a1 a2 ∧ Carry («EC13_start.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:KVO_start.1» e a1 ∧ «sem:KVO_start.2» e a2 ∧ «sem:KVO_start.3» e a3

/-- What a performance `a` of `KVO_low.1`:  `accept AadlEvent via low_reservoir` does. -/
def «sem:KVO_low.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC20.1/Q» e) (birth a) → («EC20.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `KVO_low.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:KVO_low.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC20.2/W» e) (birth a) → («EC20.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `KVO_low.3`:  `send log_event.itm via log_event` does. -/
def «sem:KVO_low.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC20.2/Q» e) (birth a) → («EC20.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `KVO_low`:  `first start; then accept AadlEvent via low_reservoir { @Assert{k=AssertKind::pos` does. -/
def «sem:KVO_low» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC20.1/Q» e) a a1 ∧ Carry («EC20.1/Q» e) a1 a2 ∧ Carry («EC20.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:KVO_low.1» e a1 ∧ «sem:KVO_low.2» e a2 ∧ «sem:KVO_low.3» e a3

/-- What a performance `a` of `KVO_empty.1`:  `accept AadlEvent via empty_reservoir` does. -/
def «sem:KVO_empty.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC21.1/Q» e) (birth a) → («EC21.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `KVO_empty.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:KVO_empty.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC21.2/W» e) (birth a) → («EC21.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `KVO_empty.3`:  `send log_event.itm via log_event` does. -/
def «sem:KVO_empty.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC21.2/Q» e) (birth a) → («EC21.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `KVO_empty`:  `first start; then accept AadlEvent via empty_reservoir { @Assert{k=AssertKind::p` does. -/
def «sem:KVO_empty» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC21.1/Q» e) a a1 ∧ Carry («EC21.1/Q» e) a1 a2 ∧ Carry («EC21.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:KVO_empty.1» e a1 ∧ «sem:KVO_empty.2» e a2 ∧ «sem:KVO_empty.3» e a3

/-- What a performance `a` of `KVO_halt.1`:  `accept AadlEvent via stop_pumping_completely` does. -/
def «sem:KVO_halt.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_halt.1/Q» e) (birth a) → («EC13_halt.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `KVO_halt.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:KVO_halt.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_halt.2/W» e) (birth a) → («EC13_halt.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `KVO_halt.3`:  `send log_event.itm via log_event` does. -/
def «sem:KVO_halt.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_halt.2/Q» e) (birth a) → («EC13_halt.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `KVO_halt`:  `first start; then accept AadlEvent via stop_pumping_completely { @Assert{k=Asser` does. -/
def «sem:KVO_halt» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC13_halt.1/Q» e) a a1 ∧ Carry («EC13_halt.1/Q» e) a1 a2 ∧ Carry («EC13_halt.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:KVO_halt.1» e a1 ∧ «sem:KVO_halt.2» e a2 ∧ «sem:KVO_halt.3» e a3

/-- What a performance `a` of `KVO_after_stop.1`:  `accept AadlEvent via pump_at_KVO_rate` does. -/
def «sem:KVO_after_stop.1» (e : Env) (a : Occurrence) : Prop :=
  ((«KVO.1/Q» e) (birth a) → («KVO.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `KVO_after_stop.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:KVO_after_stop.2» (e : Env) (a : Occurrence) : Prop :=
  ((«KVO.2/W» e) (birth a) → («KVO.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `KVO_after_stop.3`:  `send log_event.itm via log_event` does. -/
def «sem:KVO_after_stop.3» (e : Env) (a : Occurrence) : Prop :=
  ((«KVO.2/Q» e) (birth a) → («KVO.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `KVO_after_stop`:  `first start; then accept AadlEvent via pump_at_KVO_rate { @Assert{k=AssertKind::` does. -/
def «sem:KVO_after_stop» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («KVO.1/Q» e) a a1 ∧ Carry («KVO.1/Q» e) a1 a2 ∧ Carry («KVO.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:KVO_after_stop.1» e a1 ∧ «sem:KVO_after_stop.2» e a2 ∧ «sem:KVO_after_stop.3» e a3

/-- What a performance `a` of `Halt.1`:  `accept AadlEvent via stop_pumping_completely` does. -/
def «sem:Halt.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_halt.1/Q» e) (birth a) → («EC13_halt.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `Halt.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:Halt.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_halt.2/W» e) (birth a) → («EC13_halt.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `Halt.3`:  `send log_event.itm via log_event` does. -/
def «sem:Halt.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_halt.2/Q» e) (birth a) → («EC13_halt.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `Halt`:  `first start; then accept AadlEvent via stop_pumping_completely { @Assert{k=Asser` does. -/
def «sem:Halt» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC13_halt.1/Q» e) a a1 ∧ Carry («EC13_halt.1/Q» e) a1 a2 ∧ Carry («EC13_halt.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:Halt.1» e a1 ∧ «sem:Halt.2» e a2 ∧ «sem:Halt.3» e a3

/-- What a performance `a` of `Halt_after_stop.1`:  `accept AadlEvent via stop_pumping_completely` does. -/
def «sem:Halt_after_stop.1» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_halt.1/Q» e) (birth a) → («EC13_halt.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `Halt_after_stop.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:Halt_after_stop.2» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_halt.2/W» e) (birth a) → («EC13_halt.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `Halt_after_stop.3`:  `send log_event.itm via log_event` does. -/
def «sem:Halt_after_stop.3» (e : Env) (a : Occurrence) : Prop :=
  ((«EC13_halt.2/Q» e) (birth a) → («EC13_halt.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `Halt_after_stop`:  `first start; then accept AadlEvent via stop_pumping_completely { @Assert{k=Asser` does. -/
def «sem:Halt_after_stop» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («EC13_halt.1/Q» e) a a1 ∧ Carry («EC13_halt.1/Q» e) a1 a2 ∧ Carry («EC13_halt.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:Halt_after_stop.1» e a1 ∧ «sem:Halt_after_stop.2» e a2 ∧ «sem:Halt_after_stop.3» e a3

/-- What a performance `a` of `UC1_17a.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:UC1_17a.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_17a.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_17a.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_17a.2/W» e) (birth a) → («UC1_17a.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_17a.3`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_17a.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_17a.2/Q» e) (birth a) → («UC1_17a.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_17a`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:UC1_17a» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («UC1_2.1/Q» e) a a1 ∧ Carry («UC1_2.1/Q» e) a1 a2 ∧ Carry («UC1_17a.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:UC1_17a.1» e a1 ∧ «sem:UC1_17a.2» e a2 ∧ «sem:UC1_17a.3» e a3

/-- What a performance `a` of `UC1_17.1`:  `assign display_message.itm.value := iPCA_Types::Message::Remove_Needle_Then_Pres` does. -/
def «sem:UC1_17.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_17.1/W» e) (birth a) → («UC1_17.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_17.2`:  `send display_message.itm via display_message` does. -/
def «sem:UC1_17.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_17.1/Q» e) (birth a) → («UC1_17.1/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `UC1_17.3`:  `assign sound_type.itm.value := iPCA_Types::PcaSound::Silence` does. -/
def «sem:UC1_17.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_1.3/W» e) (birth a) → («UC1_1.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_17.4`:  `send sound_type.itm via sound_type` does. -/
def «sem:UC1_17.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_1.3/Q» e) (birth a) → («UC1_1.3/Q» e) (effectiveEnd a)) ∧ Occurs e.sound_type (effectiveEnd a)

/-- What a performance `a` of `UC1_17`:  `first start; then assign display_message.itm.value := iPCA_Types::Message::Remov` does. -/
def «sem:UC1_17» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart (fun _ => True) a a1 ∧ Carry («UC1_17.1/Q» e) a1 a2 ∧ Carry («UC1_17.1/Q» e) a2 a3 ∧ Carry («UC1_1.3/Q» e) a3 a4 ∧ CarryDone (fun _ => True) a4 a ∧
    «sem:UC1_17.1» e a1 ∧ «sem:UC1_17.2» e a2 ∧ «sem:UC1_17.3» e a3 ∧ «sem:UC1_17.4» e a4

/-- What a performance `a` of `UC1_18.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:UC1_18.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_18.2`:  `assign display_message.itm.value := iPCA_Types::Message::Replace_Vial_With_Flush` does. -/
def «sem:UC1_18.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_18.2/W» e) (birth a) → («UC1_18.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_18.3`:  `send display_message.itm via display_message` does. -/
def «sem:UC1_18.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_18.2/Q» e) (birth a) → («UC1_18.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `UC1_18.4`:  `assign vial_loaded.itm.value := false` does. -/
def «sem:UC1_18.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_1.5/W» e) (birth a) → («UC1_1.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_18.5`:  `send vial_loaded.itm via vial_loaded` does. -/
def «sem:UC1_18.5» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_1.5/Q» e) (birth a) → («UC1_1.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_18.6`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_18.6» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_18.6/W» e) (birth a) → («UC1_18.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_18.7`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_18.7» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_18.6/Q» e) (birth a) → («UC1_18.6/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_18`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:UC1_18» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 a7 : Occurrence,
    CarryStart («UC1_2.1/Q» e) a a1 ∧ Carry («UC1_2.1/Q» e) a1 a2 ∧ Carry («UC1_18.2/Q» e) a2 a3 ∧ Carry («UC1_18.2/Q» e) a3 a4 ∧ Carry («UC1_1.5/Q» e) a4 a5 ∧ Carry («UC1_1.5/Q» e) a5 a6 ∧ Carry («UC1_18.6/Q» e) a6 a7 ∧ CarryDone (fun _ => True) a7 a ∧
    «sem:UC1_18.1» e a1 ∧ «sem:UC1_18.2» e a2 ∧ «sem:UC1_18.3» e a3 ∧ «sem:UC1_18.4» e a4 ∧ «sem:UC1_18.5» e a5 ∧ «sem:UC1_18.6» e a6 ∧ «sem:UC1_18.7» e a7

/-- What a performance `a` of `UC8_4.1`:  `accept AadlEvent via flush_button_pressed` does. -/
def «sem:UC8_4.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC8_4.1/Q» e) (birth a) → («UC8_4.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC8_4.2`:  `assign display_message.itm.value := iPCA_Types::Message::Flushing_Press_Stop_To_` does. -/
def «sem:UC8_4.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC8_4.2/W» e) (birth a) → («UC8_4.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC8_4.3`:  `send display_message.itm via display_message` does. -/
def «sem:UC8_4.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC8_4.2/Q» e) (birth a) → («UC8_4.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `UC8_4.4`:  `send new AadlEvent() via begin_flushing` does. -/
def «sem:UC8_4.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC8_4.2/Q» e) (birth a) → («UC8_4.2/Q» e) (effectiveEnd a)) ∧ Occurs e.begin_flushing (effectiveEnd a)

/-- What a performance `a` of `UC8_4.5`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC8_4.5» (e : Env) (a : Occurrence) : Prop :=
  ((«UC8_4.5/W» e) (birth a) → («UC8_4.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC8_4.6`:  `send log_event.itm via log_event` does. -/
def «sem:UC8_4.6» (e : Env) (a : Occurrence) : Prop :=
  ((«UC8_4.5/Q» e) (birth a) → («UC8_4.5/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC8_4`:  `first start; then accept AadlEvent via flush_button_pressed { @Assert{k=AssertKi` does. -/
def «sem:UC8_4» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («UC8_4.1/Q» e) a a1 ∧ Carry («UC8_4.1/Q» e) a1 a2 ∧ Carry («UC8_4.2/Q» e) a2 a3 ∧ Carry («UC8_4.2/Q» e) a3 a4 ∧ Carry («UC8_4.2/Q» e) a4 a5 ∧ Carry («UC8_4.5/Q» e) a5 a6 ∧ CarryDone (fun _ => True) a6 a ∧
    «sem:UC8_4.1» e a1 ∧ «sem:UC8_4.2» e a2 ∧ «sem:UC8_4.3» e a3 ∧ «sem:UC8_4.4» e a4 ∧ «sem:UC8_4.5» e a5 ∧ «sem:UC8_4.6» e a6

/-- What a performance `a` of `UC8_5.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:UC8_5.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC8_5.2`:  `assign display_message.itm.value := iPCA_Types::Message::Remove_Flushing_Liquid_` does. -/
def «sem:UC8_5.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC8_5.2/W» e) (birth a) → («UC8_5.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC8_5.3`:  `send display_message.itm via display_message` does. -/
def «sem:UC8_5.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC8_5.2/Q» e) (birth a) → («UC8_5.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `UC8_5.4`:  `send new AadlEvent() via end_flushing` does. -/
def «sem:UC8_5.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC8_5.2/Q» e) (birth a) → («UC8_5.2/Q» e) (effectiveEnd a)) ∧ Occurs e.end_flushing (effectiveEnd a)

/-- What a performance `a` of `UC8_5.5`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC8_5.5» (e : Env) (a : Occurrence) : Prop :=
  ((«UC8_5.5/W» e) (birth a) → («UC8_5.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC8_5.6`:  `send log_event.itm via log_event` does. -/
def «sem:UC8_5.6» (e : Env) (a : Occurrence) : Prop :=
  ((«UC8_5.5/Q» e) (birth a) → («UC8_5.5/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC8_5`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:UC8_5» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : Occurrence,
    CarryStart («UC1_2.1/Q» e) a a1 ∧ Carry («UC1_2.1/Q» e) a1 a2 ∧ Carry («UC8_5.2/Q» e) a2 a3 ∧ Carry («UC8_5.2/Q» e) a3 a4 ∧ Carry («UC8_5.2/Q» e) a4 a5 ∧ Carry («UC8_5.5/Q» e) a5 a6 ∧ CarryDone (fun _ => True) a6 a ∧
    «sem:UC8_5.1» e a1 ∧ «sem:UC8_5.2» e a2 ∧ «sem:UC8_5.3» e a3 ∧ «sem:UC8_5.4» e a4 ∧ «sem:UC8_5.5» e a5 ∧ «sem:UC8_5.6» e a6

/-- What a performance `a` of `UC1_19.1`:  `accept AadlEvent via stop_button_pressed` does. -/
def «sem:UC1_19.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_2.1/Q» e) (birth a) → («UC1_2.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_19.2`:  `assign display_message.itm.value := iPCA_Types::Message::turn_off` does. -/
def «sem:UC1_19.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_19.2/W» e) (birth a) → («UC1_19.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_19.3`:  `send display_message.itm via display_message` does. -/
def «sem:UC1_19.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_19.2/Q» e) (birth a) → («UC1_19.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `UC1_19.4`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_19.4» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_19.4/W» e) (birth a) → («UC1_19.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_19.5`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_19.5» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_19.4/Q» e) (birth a) → («UC1_19.4/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_19`:  `first start; then accept AadlEvent via stop_button_pressed { @Assert{k=AssertKin` does. -/
def «sem:UC1_19» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 a5 : Occurrence,
    CarryStart («UC1_2.1/Q» e) a a1 ∧ Carry («UC1_2.1/Q» e) a1 a2 ∧ Carry («UC1_19.2/Q» e) a2 a3 ∧ Carry («UC1_19.2/Q» e) a3 a4 ∧ Carry («UC1_19.4/Q» e) a4 a5 ∧ CarryDone (fun _ => True) a5 a ∧
    «sem:UC1_19.1» e a1 ∧ «sem:UC1_19.2» e a2 ∧ «sem:UC1_19.3» e a3 ∧ «sem:UC1_19.4» e a4 ∧ «sem:UC1_19.5» e a5

/-- What a performance `a` of `UC1_19a.1`:  `accept AadlEvent via turn_off` does. -/
def «sem:UC1_19a.1» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_19a.1/Q» e) (birth a) → («UC1_19a.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_19a.2`:  `assign log_event.itm.value := new iPCA_Types::EventRecord( seconds(localClock.cu` does. -/
def «sem:UC1_19a.2» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_19a.2/W» e) (birth a) → («UC1_19a.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `UC1_19a.3`:  `send log_event.itm via log_event` does. -/
def «sem:UC1_19a.3» (e : Env) (a : Occurrence) : Prop :=
  ((«UC1_19a.2/Q» e) (birth a) → («UC1_19a.2/Q» e) (effectiveEnd a)) ∧ Occurs e.log_event (effectiveEnd a)

/-- What a performance `a` of `UC1_19a`:  `first start; then accept AadlEvent via turn_off { @Assert{k=AssertKind::post; f=` does. -/
def «sem:UC1_19a» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («UC1_19a.1/Q» e) a a1 ∧ Carry («UC1_19a.1/Q» e) a1 a2 ∧ Carry («UC1_19a.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:UC1_19a.1» e a1 ∧ «sem:UC1_19a.2» e a2 ∧ «sem:UC1_19a.3» e a3

open BT_2.Boss_Thread.i in
section
theorem «tri:UC1_1.1» (e : Env) (a : Occurrence) (h : «sem:UC1_1.1» e a) :
    Triple (fun _ => True) a («UC1_1.1/Q» e) :=
  reduce_assignment h (fun t h => («UC1_1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t)))

theorem «tri:UC1_1.2» (e : Env) (a : Occurrence) (h : «sem:UC1_1.2» e a) :
    Triple («UC1_1.1/Q» e) a («UC1_1.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_1.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_1.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_1.3» (e : Env) (a : Occurrence) (h : «sem:UC1_1.3» e a) :
    Triple («UC1_1.1/Q» e) a («UC1_1.3/Q» e) :=
  reduce_assignment h (fun t h => («UC1_1.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_1.4» (e : Env) (a : Occurrence) (h : «sem:UC1_1.4» e a) :
    Triple («UC1_1.3/Q» e) a («UC1_1.3/Q» e) :=
  (reduce_send_event_port (M := («UC1_1.3/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_1.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_1.5» (e : Env) (a : Occurrence) (h : «sem:UC1_1.5» e a) :
    Triple («UC1_1.3/Q» e) a («UC1_1.5/Q» e) :=
  reduce_assignment h (fun t h => («UC1_1.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_1.6» (e : Env) (a : Occurrence) (h : «sem:UC1_1.6» e a) :
    Triple («UC1_1.5/Q» e) a («UC1_1.5/Q» e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun _ h => h)).1

theorem «tri:UC1_1.7» (e : Env) (a : Occurrence) (h : «sem:UC1_1.7» e a) :
    Triple («UC1_1.5/Q» e) a («UC1_1.7/Q» e) :=
  reduce_assignment h (fun t h => («UC1_1.7.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_1.8» (e : Env) (a : Occurrence) (h : «sem:UC1_1.8» e a) :
    Triple («UC1_1.7/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_1» (e : Env) (a : Occurrence) (h : «sem:UC1_1» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC4.1» (e : Env) (a : Occurrence) (h : «sem:EC4.1» e a) :
    Triple («EC4.1/Q» e) a («EC4.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC4.2» (e : Env) (a : Occurrence) (h : «sem:EC4.2» e a) :
    Triple («EC4.1/Q» e) a («EC4.2/Q» e) :=
  reduce_assignment h (fun t h => («EC4.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC4.3» (e : Env) (a : Occurrence) (h : «sem:EC4.3» e a) :
    Triple («EC4.2/Q» e) a («EC4.2/Q» e) :=
  (reduce_send_event_port (M := («EC4.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC4.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC4.4» (e : Env) (a : Occurrence) (h : «sem:EC4.4» e a) :
    Triple («EC4.2/Q» e) a («EC4.4/Q» e) :=
  reduce_assignment h (fun t h => («EC4.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC4.5» (e : Env) (a : Occurrence) (h : «sem:EC4.5» e a) :
    Triple («EC4.4/Q» e) a («EC4.4/Q» e) :=
  (reduce_send_event_port (M := («EC4.4/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC4.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC4.6» (e : Env) (a : Occurrence) (h : «sem:EC4.6» e a) :
    Triple («EC4.4/Q» e) a («EC4.6/Q» e) :=
  reduce_assignment h (fun t h => («EC4.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC4.7» (e : Env) (a : Occurrence) (h : «sem:EC4.7» e a) :
    Triple («EC4.6/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC4» (e : Env) (a : Occurrence) (h : «sem:EC4» e a) :
    Triple («EC4.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC4a.1» (e : Env) (a : Occurrence) (h : «sem:EC4a.1» e a) :
    Triple («UC1_1.3/W» e) a («UC1_1.3/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:EC4a.2» (e : Env) (a : Occurrence) (h : «sem:EC4a.2» e a) :
    Triple («UC1_1.3/Q» e) a («UC1_1.3/Q» e) :=
  (reduce_send_event_port (M := («UC1_1.3/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC4a.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC4a.3» (e : Env) (a : Occurrence) (h : «sem:EC4a.3» e a) :
    Triple («UC1_1.3/Q» e) a («EC4a.3/Q» e) :=
  reduce_assignment h (fun t h => («EC4a.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC4a.4» (e : Env) (a : Occurrence) (h : «sem:EC4a.4» e a) :
    Triple («EC4a.3/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC4a» (e : Env) (a : Occurrence) (h : «sem:EC4a» e a) :
    Triple («UC1_1.3/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC4b.1» (e : Env) (a : Occurrence) (h : «sem:EC4b.1» e a) :
    Triple («EC4b.1/Q» e) a («EC4b.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC4b.2» (e : Env) (a : Occurrence) (h : «sem:EC4b.2» e a) :
    Triple («EC4b.1/Q» e) a («EC4b.2/Q» e) :=
  reduce_assignment h (fun t h => («EC4b.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC4b.3» (e : Env) (a : Occurrence) (h : «sem:EC4b.3» e a) :
    Triple («EC4b.2/Q» e) a («EC4b.2/Q» e) :=
  (reduce_send_event_port (M := («EC4b.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC4b.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC4b.4» (e : Env) (a : Occurrence) (h : «sem:EC4b.4» e a) :
    Triple («EC4b.2/Q» e) a («EC4.4/Q» e) :=
  reduce_assignment h (fun t h => («EC4b.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC4b.5» (e : Env) (a : Occurrence) (h : «sem:EC4b.5» e a) :
    Triple («EC4.4/Q» e) a («EC4.4/Q» e) :=
  (reduce_send_event_port (M := («EC4.4/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC4b.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC4b.6» (e : Env) (a : Occurrence) (h : «sem:EC4b.6» e a) :
    Triple («EC4.4/Q» e) a («EC4b.6/Q» e) :=
  reduce_assignment h (fun t h => («EC4b.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC4b.7» (e : Env) (a : Occurrence) (h : «sem:EC4b.7» e a) :
    Triple («EC4b.6/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC4b» (e : Env) (a : Occurrence) (h : «sem:EC4b» e a) :
    Triple («EC4b.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_2.1» (e : Env) (a : Occurrence) (h : «sem:UC1_2.1» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_2.2» (e : Env) (a : Occurrence) (h : «sem:UC1_2.2» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.2/Q» e) :=
  reduce_assignment h (fun t h => («UC1_2.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_2.3» (e : Env) (a : Occurrence) (h : «sem:UC1_2.3» e a) :
    Triple («UC1_2.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_2» (e : Env) (a : Occurrence) (h : «sem:UC1_2» e a) :
    Triple («UC1_2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC17.1» (e : Env) (a : Occurrence) (h : «sem:EC17.1» e a) :
    Triple («EC17.1/W» e) a («EC17.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:EC17.2» (e : Env) (a : Occurrence) (h : «sem:EC17.2» e a) :
    Triple («EC17.1/Q» e) a («EC17.1/Q» e) :=
  (reduce_send_event_port (M := («EC17.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC17.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC17.3» (e : Env) (a : Occurrence) (h : «sem:EC17.3» e a) :
    Triple («EC17.1/Q» e) a («UC1_1.3/Q» e) :=
  reduce_assignment h (fun t h => («EC17.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC17.4» (e : Env) (a : Occurrence) (h : «sem:EC17.4» e a) :
    Triple («UC1_1.3/Q» e) a («UC1_1.3/Q» e) :=
  (reduce_send_event_port (M := («UC1_1.3/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC17.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC17.5» (e : Env) (a : Occurrence) (h : «sem:EC17.5» e a) :
    Triple («UC1_1.3/Q» e) a («EC17.5/Q» e) :=
  reduce_assignment h (fun t h => («EC17.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC17.6» (e : Env) (a : Occurrence) (h : «sem:EC17.6» e a) :
    Triple («EC17.5/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC17» (e : Env) (a : Occurrence) (h : «sem:EC17» e a) :
    Triple («EC17.1/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC17a_stop_button_pressed.1» (e : Env) (a : Occurrence) (h : «sem:EC17a_stop_button_pressed.1» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC17a_stop_button_pressed.2» (e : Env) (a : Occurrence) (h : «sem:EC17a_stop_button_pressed.2» e a) :
    Triple («UC1_2.1/Q» e) a («EC17a_stop_button_pressed.2/Q» e) :=
  reduce_assignment h (fun t h => («EC17a_stop_button_pressed.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC17a_stop_button_pressed.3» (e : Env) (a : Occurrence) (h : «sem:EC17a_stop_button_pressed.3» e a) :
    Triple («EC17a_stop_button_pressed.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC17a_stop_button_pressed» (e : Env) (a : Occurrence) (h : «sem:EC17a_stop_button_pressed» e a) :
    Triple («UC1_2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC17a_timeout.1» (e : Env) (a : Occurrence) (h : «sem:EC17a_timeout.1» e a) :
    Triple («EC4a.3/W» e) a («EC4a.3/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:EC17a_timeout.2» (e : Env) (a : Occurrence) (h : «sem:EC17a_timeout.2» e a) :
    Triple («EC4a.3/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC17a_timeout» (e : Env) (a : Occurrence) (h : «sem:EC17a_timeout» e a) :
    Triple («EC4a.3/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_3.1» (e : Env) (a : Occurrence) (h : «sem:UC1_3.1» e a) :
    Triple (fun _ => True) a («UC1_3.1/Q» e) :=
  reduce_assignment h (fun t h => («UC1_3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t)))

theorem «tri:UC1_3.2» (e : Env) (a : Occurrence) (h : «sem:UC1_3.2» e a) :
    Triple («UC1_3.1/Q» e) a («UC1_3.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_3.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_3.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_3.3» (e : Env) (a : Occurrence) (h : «sem:UC1_3.3» e a) :
    Triple («UC1_3.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_3» (e : Env) (a : Occurrence) (h : «sem:UC1_3» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_3a.1» (e : Env) (a : Occurrence) (h : «sem:UC1_3a.1» e a) :
    Triple («UC1_3a.1/Q» e) a («UC1_3a.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_3a.2» (e : Env) (a : Occurrence) (h : «sem:UC1_3a.2» e a) :
    Triple («UC1_3a.1/Q» e) a («UC1_3a.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_3a.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_3a.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_3a.3» (e : Env) (a : Occurrence) (h : «sem:UC1_3a.3» e a) :
    Triple («UC1_3a.1/Q» e) a («UC1_3a.3/Q» e) :=
  reduce_assignment h (fun t h => («UC1_3a.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_3a.4» (e : Env) (a : Occurrence) (h : «sem:UC1_3a.4» e a) :
    Triple («UC1_3a.3/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_3a» (e : Env) (a : Occurrence) (h : «sem:UC1_3a» e a) :
    Triple («UC1_3a.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_3_rescan.1» (e : Env) (a : Occurrence) (h : «sem:UC1_3_rescan.1» e a) :
    Triple («UC1_3_rescan.1/W» e) a («UC1_3_rescan.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:UC1_3_rescan.2» (e : Env) (a : Occurrence) (h : «sem:UC1_3_rescan.2» e a) :
    Triple («UC1_3_rescan.1/Q» e) a («UC1_3_rescan.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_3_rescan.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_3_rescan.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_3_rescan.3» (e : Env) (a : Occurrence) (h : «sem:UC1_3_rescan.3» e a) :
    Triple («UC1_3_rescan.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_3_rescan» (e : Env) (a : Occurrence) (h : «sem:UC1_3_rescan» e a) :
    Triple («UC1_3_rescan.1/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_4.1» (e : Env) (a : Occurrence) (h : «sem:UC1_4.1» e a) :
    Triple («UC1_4.1/Q» e) a («UC1_4.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_4.2» (e : Env) (a : Occurrence) (h : «sem:UC1_4.2» e a) :
    Triple («UC1_4.1/Q» e) a («UC1_4.2/Q» e) :=
  reduce_assignment h (fun t h => («UC1_4.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_4.3» (e : Env) (a : Occurrence) (h : «sem:UC1_4.3» e a) :
    Triple («UC1_4.2/Q» e) a («UC1_4.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_4.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_4.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_4.4» (e : Env) (a : Occurrence) (h : «sem:UC1_4.4» e a) :
    Triple («UC1_4.2/Q» e) a («UC1_4.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_4.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_4.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_4.5» (e : Env) (a : Occurrence) (h : «sem:UC1_4.5» e a) :
    Triple («UC1_4.2/Q» e) a («UC1_4.5/Q» e) :=
  reduce_assignment h (fun t h => («UC1_4.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_4.6» (e : Env) (a : Occurrence) (h : «sem:UC1_4.6» e a) :
    Triple («UC1_4.5/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_4» (e : Env) (a : Occurrence) (h : «sem:UC1_4» e a) :
    Triple («UC1_4.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC14.1» (e : Env) (a : Occurrence) (h : «sem:EC14.1» e a) :
    Triple («EC14.1/Q» e) a («EC14.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC14.2» (e : Env) (a : Occurrence) (h : «sem:EC14.2» e a) :
    Triple («EC14.1/Q» e) a («EC14.2/Q» e) :=
  reduce_assignment h (fun t h => («EC14.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC14.3» (e : Env) (a : Occurrence) (h : «sem:EC14.3» e a) :
    Triple («EC14.2/Q» e) a («EC14.2/Q» e) :=
  (reduce_send_event_port (M := («EC14.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC14.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC14.4» (e : Env) (a : Occurrence) (h : «sem:EC14.4» e a) :
    Triple («EC14.2/Q» e) a («EC14.4/Q» e) :=
  reduce_assignment h (fun t h => («EC14.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC14.5» (e : Env) (a : Occurrence) (h : «sem:EC14.5» e a) :
    Triple («EC14.4/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC14» (e : Env) (a : Occurrence) (h : «sem:EC14» e a) :
    Triple («EC14.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC14a_stop_button_pressed.1» (e : Env) (a : Occurrence) (h : «sem:EC14a_stop_button_pressed.1» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC14a_stop_button_pressed.2» (e : Env) (a : Occurrence) (h : «sem:EC14a_stop_button_pressed.2» e a) :
    Triple («UC1_2.1/Q» e) a («EC17a_stop_button_pressed.2/Q» e) :=
  reduce_assignment h (fun t h => («EC14a_stop_button_pressed.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC14a_stop_button_pressed.3» (e : Env) (a : Occurrence) (h : «sem:EC14a_stop_button_pressed.3» e a) :
    Triple («EC17a_stop_button_pressed.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC14a_stop_button_pressed» (e : Env) (a : Occurrence) (h : «sem:EC14a_stop_button_pressed» e a) :
    Triple («UC1_2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC14a_timeout.1» (e : Env) (a : Occurrence) (h : «sem:EC14a_timeout.1» e a) :
    Triple («EC4a.3/W» e) a («EC4a.3/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:EC14a_timeout.2» (e : Env) (a : Occurrence) (h : «sem:EC14a_timeout.2» e a) :
    Triple («EC4a.3/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC14a_timeout» (e : Env) (a : Occurrence) (h : «sem:EC14a_timeout» e a) :
    Triple («EC4a.3/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_5.1» (e : Env) (a : Occurrence) (h : «sem:UC1_5.1» e a) :
    Triple («UC1_3a.1/Q» e) a («UC1_3a.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_5.2» (e : Env) (a : Occurrence) (h : «sem:UC1_5.2» e a) :
    Triple («UC1_3a.1/Q» e) a («UC1_3a.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_3a.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_5.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_5.3» (e : Env) (a : Occurrence) (h : «sem:UC1_5.3» e a) :
    Triple («UC1_3a.1/Q» e) a («UC1_5.3/Q» e) :=
  reduce_assignment h (fun t h => («UC1_5.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_5.4» (e : Env) (a : Occurrence) (h : «sem:UC1_5.4» e a) :
    Triple («UC1_5.3/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_5» (e : Env) (a : Occurrence) (h : «sem:UC1_5» e a) :
    Triple («UC1_3a.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_6.1» (e : Env) (a : Occurrence) (h : «sem:UC1_6.1» e a) :
    Triple («UC1_4.1/Q» e) a («UC1_4.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_6.2» (e : Env) (a : Occurrence) (h : «sem:UC1_6.2» e a) :
    Triple («UC1_4.1/Q» e) a («UC1_6.2/Q» e) :=
  reduce_assignment h (fun t h => («UC1_6.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_6.3» (e : Env) (a : Occurrence) (h : «sem:UC1_6.3» e a) :
    Triple («UC1_6.2/Q» e) a («UC1_6.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_6.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_6.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_6.4» (e : Env) (a : Occurrence) (h : «sem:UC1_6.4» e a) :
    Triple («UC1_6.2/Q» e) a («UC1_6.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_6.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_6.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_6.5» (e : Env) (a : Occurrence) (h : «sem:UC1_6.5» e a) :
    Triple («UC1_6.2/Q» e) a («UC1_6.5/Q» e) :=
  reduce_assignment h (fun t h => («UC1_6.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_6.6» (e : Env) (a : Occurrence) (h : «sem:UC1_6.6» e a) :
    Triple («UC1_6.5/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_6» (e : Env) (a : Occurrence) (h : «sem:UC1_6» e a) :
    Triple («UC1_4.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC15.1» (e : Env) (a : Occurrence) (h : «sem:EC15.1» e a) :
    Triple («EC14.1/Q» e) a («EC14.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC15.2» (e : Env) (a : Occurrence) (h : «sem:EC15.2» e a) :
    Triple («EC14.1/Q» e) a («EC15.2/Q» e) :=
  reduce_assignment h (fun t h => («EC15.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC15.3» (e : Env) (a : Occurrence) (h : «sem:EC15.3» e a) :
    Triple («EC15.2/Q» e) a («EC15.2/Q» e) :=
  (reduce_send_event_port (M := («EC15.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC15.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC15.4» (e : Env) (a : Occurrence) (h : «sem:EC15.4» e a) :
    Triple («EC15.2/Q» e) a («EC15.4/Q» e) :=
  reduce_assignment h (fun t h => («EC15.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC15.5» (e : Env) (a : Occurrence) (h : «sem:EC15.5» e a) :
    Triple («EC15.4/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC15» (e : Env) (a : Occurrence) (h : «sem:EC15» e a) :
    Triple («EC14.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC15a_stop_button_pressed.1» (e : Env) (a : Occurrence) (h : «sem:EC15a_stop_button_pressed.1» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC15a_stop_button_pressed.2» (e : Env) (a : Occurrence) (h : «sem:EC15a_stop_button_pressed.2» e a) :
    Triple («UC1_2.1/Q» e) a («EC17a_stop_button_pressed.2/Q» e) :=
  reduce_assignment h (fun t h => («EC15a_stop_button_pressed.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC15a_stop_button_pressed.3» (e : Env) (a : Occurrence) (h : «sem:EC15a_stop_button_pressed.3» e a) :
    Triple («EC17a_stop_button_pressed.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC15a_stop_button_pressed» (e : Env) (a : Occurrence) (h : «sem:EC15a_stop_button_pressed» e a) :
    Triple («UC1_2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC15a_timeout.1» (e : Env) (a : Occurrence) (h : «sem:EC15a_timeout.1» e a) :
    Triple («EC4a.3/W» e) a («EC4a.3/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:EC15a_timeout.2» (e : Env) (a : Occurrence) (h : «sem:EC15a_timeout.2» e a) :
    Triple («EC4a.3/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC15a_timeout» (e : Env) (a : Occurrence) (h : «sem:EC15a_timeout» e a) :
    Triple («EC4a.3/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_7.1» (e : Env) (a : Occurrence) (h : «sem:UC1_7.1» e a) :
    Triple («UC1_3a.1/Q» e) a («UC1_3a.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_7.2» (e : Env) (a : Occurrence) (h : «sem:UC1_7.2» e a) :
    Triple («UC1_3a.1/Q» e) a («UC1_3a.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_3a.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_7.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_7.3» (e : Env) (a : Occurrence) (h : «sem:UC1_7.3» e a) :
    Triple («UC1_3a.1/Q» e) a («UC1_7.3/Q» e) :=
  reduce_assignment h (fun t h => («UC1_7.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_7.4» (e : Env) (a : Occurrence) (h : «sem:UC1_7.4» e a) :
    Triple («UC1_7.3/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_7» (e : Env) (a : Occurrence) (h : «sem:UC1_7» e a) :
    Triple («UC1_3a.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_8.1» (e : Env) (a : Occurrence) (h : «sem:UC1_8.1» e a) :
    Triple («UC1_4.1/Q» e) a («UC1_4.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_8.2» (e : Env) (a : Occurrence) (h : «sem:UC1_8.2» e a) :
    Triple («UC1_4.1/Q» e) a («UC1_4.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_4.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_8.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_8.3» (e : Env) (a : Occurrence) (h : «sem:UC1_8.3» e a) :
    Triple («UC1_4.1/Q» e) a («UC1_8.3/Q» e) :=
  reduce_assignment h (fun t h => («UC1_8.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_8.4» (e : Env) (a : Occurrence) (h : «sem:UC1_8.4» e a) :
    Triple («UC1_8.3/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_8» (e : Env) (a : Occurrence) (h : «sem:UC1_8» e a) :
    Triple («UC1_4.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC16.1» (e : Env) (a : Occurrence) (h : «sem:EC16.1» e a) :
    Triple («EC14.1/Q» e) a («EC14.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC16.2» (e : Env) (a : Occurrence) (h : «sem:EC16.2» e a) :
    Triple («EC14.1/Q» e) a («EC16.2/Q» e) :=
  reduce_assignment h (fun t h => («EC16.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC16.3» (e : Env) (a : Occurrence) (h : «sem:EC16.3» e a) :
    Triple («EC16.2/Q» e) a («EC16.2/Q» e) :=
  (reduce_send_event_port (M := («EC16.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC16.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC16.4» (e : Env) (a : Occurrence) (h : «sem:EC16.4» e a) :
    Triple («EC16.2/Q» e) a («EC16.4/Q» e) :=
  reduce_assignment h (fun t h => («EC16.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC16.5» (e : Env) (a : Occurrence) (h : «sem:EC16.5» e a) :
    Triple («EC16.4/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC16» (e : Env) (a : Occurrence) (h : «sem:EC16» e a) :
    Triple («EC14.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC16a_stop_button_pressed.1» (e : Env) (a : Occurrence) (h : «sem:EC16a_stop_button_pressed.1» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC16a_stop_button_pressed.2» (e : Env) (a : Occurrence) (h : «sem:EC16a_stop_button_pressed.2» e a) :
    Triple («UC1_2.1/Q» e) a («EC17a_stop_button_pressed.2/Q» e) :=
  reduce_assignment h (fun t h => («EC16a_stop_button_pressed.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC16a_stop_button_pressed.3» (e : Env) (a : Occurrence) (h : «sem:EC16a_stop_button_pressed.3» e a) :
    Triple («EC17a_stop_button_pressed.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC16a_stop_button_pressed» (e : Env) (a : Occurrence) (h : «sem:EC16a_stop_button_pressed» e a) :
    Triple («UC1_2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC16a_timeout.1» (e : Env) (a : Occurrence) (h : «sem:EC16a_timeout.1» e a) :
    Triple («EC4a.3/W» e) a («EC4a.3/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:EC16a_timeout.2» (e : Env) (a : Occurrence) (h : «sem:EC16a_timeout.2» e a) :
    Triple («EC4a.3/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC16a_timeout» (e : Env) (a : Occurrence) (h : «sem:EC16a_timeout» e a) :
    Triple («EC4a.3/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_9a.1» (e : Env) (a : Occurrence) (h : «sem:UC1_9a.1» e a) :
    Triple («UC1_9a.1/Q» e) a («UC1_9a.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_9a.2» (e : Env) (a : Occurrence) (h : «sem:UC1_9a.2» e a) :
    Triple («UC1_9a.1/Q» e) a («UC1_9a.2/Q» e) :=
  reduce_assignment h (fun t h => («UC1_9a.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_9a.3» (e : Env) (a : Occurrence) (h : «sem:UC1_9a.3» e a) :
    Triple («UC1_9a.2/Q» e) a («UC1_9a.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_9a.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_9a.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_9a.4» (e : Env) (a : Occurrence) (h : «sem:UC1_9a.4» e a) :
    Triple («UC1_9a.2/Q» e) a («UC1_9a.4/Q» e) :=
  reduce_assignment h (fun t h => («UC1_9a.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_9a.5» (e : Env) (a : Occurrence) (h : «sem:UC1_9a.5» e a) :
    Triple («UC1_9a.4/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_9a» (e : Env) (a : Occurrence) (h : «sem:UC1_9a» e a) :
    Triple («UC1_9a.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_9b_stop_button_pressed.1» (e : Env) (a : Occurrence) (h : «sem:UC1_9b_stop_button_pressed.1» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_9b_stop_button_pressed.2» (e : Env) (a : Occurrence) (h : «sem:UC1_9b_stop_button_pressed.2» e a) :
    Triple («UC1_2.1/Q» e) a («EC17a_stop_button_pressed.2/Q» e) :=
  reduce_assignment h (fun t h => («UC1_9b_stop_button_pressed.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_9b_stop_button_pressed.3» (e : Env) (a : Occurrence) (h : «sem:UC1_9b_stop_button_pressed.3» e a) :
    Triple («EC17a_stop_button_pressed.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_9b_stop_button_pressed» (e : Env) (a : Occurrence) (h : «sem:UC1_9b_stop_button_pressed» e a) :
    Triple («UC1_2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_9b_timeout.1» (e : Env) (a : Occurrence) (h : «sem:UC1_9b_timeout.1» e a) :
    Triple («EC4a.3/W» e) a («EC4a.3/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:UC1_9b_timeout.2» (e : Env) (a : Occurrence) (h : «sem:UC1_9b_timeout.2» e a) :
    Triple («EC4a.3/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_9b_timeout» (e : Env) (a : Occurrence) (h : «sem:UC1_9b_timeout» e a) :
    Triple («EC4a.3/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC3.1» (e : Env) (a : Occurrence) (h : «sem:EC3.1» e a) :
    Triple («EC3.1/Q» e) a («EC3.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC3.2» (e : Env) (a : Occurrence) (h : «sem:EC3.2» e a) :
    Triple («EC3.1/Q» e) a («EC3.2/Q» e) :=
  reduce_assignment h (fun t h => («EC3.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC3.3» (e : Env) (a : Occurrence) (h : «sem:EC3.3» e a) :
    Triple («EC3.2/Q» e) a («EC3.2/Q» e) :=
  (reduce_send_event_port (M := («EC3.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC3.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC3.4» (e : Env) (a : Occurrence) (h : «sem:EC3.4» e a) :
    Triple («EC3.2/Q» e) a («EC3.4/Q» e) :=
  reduce_assignment h (fun t h => («EC3.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC3.5» (e : Env) (a : Occurrence) (h : «sem:EC3.5» e a) :
    Triple («EC3.4/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC3» (e : Env) (a : Occurrence) (h : «sem:EC3» e a) :
    Triple («EC3.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC3a_stop_button_pressed.1» (e : Env) (a : Occurrence) (h : «sem:EC3a_stop_button_pressed.1» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC3a_stop_button_pressed.2» (e : Env) (a : Occurrence) (h : «sem:EC3a_stop_button_pressed.2» e a) :
    Triple («UC1_2.1/Q» e) a («EC17a_stop_button_pressed.2/Q» e) :=
  reduce_assignment h (fun t h => («EC3a_stop_button_pressed.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC3a_stop_button_pressed.3» (e : Env) (a : Occurrence) (h : «sem:EC3a_stop_button_pressed.3» e a) :
    Triple («EC17a_stop_button_pressed.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC3a_stop_button_pressed» (e : Env) (a : Occurrence) (h : «sem:EC3a_stop_button_pressed» e a) :
    Triple («UC1_2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC3a_timeout.1» (e : Env) (a : Occurrence) (h : «sem:EC3a_timeout.1» e a) :
    Triple («EC4a.3/W» e) a («EC4a.3/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:EC3a_timeout.2» (e : Env) (a : Occurrence) (h : «sem:EC3a_timeout.2» e a) :
    Triple («EC4a.3/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC3a_timeout» (e : Env) (a : Occurrence) (h : «sem:EC3a_timeout» e a) :
    Triple («EC4a.3/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC2.1» (e : Env) (a : Occurrence) (h : «sem:EC2.1» e a) :
    Triple («EC2.1/Q» e) a («EC2.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC2.2» (e : Env) (a : Occurrence) (h : «sem:EC2.2» e a) :
    Triple («EC2.1/Q» e) a («EC2.2/Q» e) :=
  reduce_assignment h (fun t h => («EC2.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC2.3» (e : Env) (a : Occurrence) (h : «sem:EC2.3» e a) :
    Triple («EC2.2/Q» e) a («EC2.2/Q» e) :=
  (reduce_send_event_port (M := («EC2.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC2.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC2.4» (e : Env) (a : Occurrence) (h : «sem:EC2.4» e a) :
    Triple («EC2.2/Q» e) a («EC2.4/Q» e) :=
  reduce_assignment h (fun t h => («EC2.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC2.5» (e : Env) (a : Occurrence) (h : «sem:EC2.5» e a) :
    Triple («EC2.4/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC2» (e : Env) (a : Occurrence) (h : «sem:EC2» e a) :
    Triple («EC2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC2a_stop_button_pressed.1» (e : Env) (a : Occurrence) (h : «sem:EC2a_stop_button_pressed.1» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC2a_stop_button_pressed.2» (e : Env) (a : Occurrence) (h : «sem:EC2a_stop_button_pressed.2» e a) :
    Triple («UC1_2.1/Q» e) a («EC17a_stop_button_pressed.2/Q» e) :=
  reduce_assignment h (fun t h => («EC2a_stop_button_pressed.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC2a_stop_button_pressed.3» (e : Env) (a : Occurrence) (h : «sem:EC2a_stop_button_pressed.3» e a) :
    Triple («EC17a_stop_button_pressed.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC2a_stop_button_pressed» (e : Env) (a : Occurrence) (h : «sem:EC2a_stop_button_pressed» e a) :
    Triple («UC1_2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC2a_timeout.1» (e : Env) (a : Occurrence) (h : «sem:EC2a_timeout.1» e a) :
    Triple («EC4a.3/W» e) a («EC4a.3/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:EC2a_timeout.2» (e : Env) (a : Occurrence) (h : «sem:EC2a_timeout.2» e a) :
    Triple («EC4a.3/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC2a_timeout» (e : Env) (a : Occurrence) (h : «sem:EC2a_timeout» e a) :
    Triple («EC4a.3/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_9c.1» (e : Env) (a : Occurrence) (h : «sem:UC1_9c.1» e a) :
    Triple («UC1_9c.1/Q» e) a («UC1_9c.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_9c.2» (e : Env) (a : Occurrence) (h : «sem:UC1_9c.2» e a) :
    Triple («UC1_9c.1/Q» e) a («UC1_9c.2/Q» e) :=
  reduce_assignment h (fun t h => («UC1_9c.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_9c.3» (e : Env) (a : Occurrence) (h : «sem:UC1_9c.3» e a) :
    Triple («UC1_9c.2/Q» e) a («UC1_9c.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_9c.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_9c.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_9c.4» (e : Env) (a : Occurrence) (h : «sem:UC1_9c.4» e a) :
    Triple («UC1_9c.2/Q» e) a («UC1_9c.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_9c.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_9c.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_9c.5» (e : Env) (a : Occurrence) (h : «sem:UC1_9c.5» e a) :
    Triple («UC1_9c.2/Q» e) a («UC1_9c.5/Q» e) :=
  reduce_assignment h (fun t h => («UC1_9c.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_9c.6» (e : Env) (a : Occurrence) (h : «sem:UC1_9c.6» e a) :
    Triple («UC1_9c.5/Q» e) a (M_UC1_10_display_insert_vial e) :=
  (reduce_send_event_port (M := («UC1_9c.5/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_9c.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_9c» (e : Env) (a : Occurrence) (h : «sem:UC1_9c» e a) :
    Triple («UC1_9c.1/Q» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:UC1_9c.1» e a1 hs1)) hc1 («tri:UC1_9c.2» e a2 hs2)) hc2 («tri:UC1_9c.3» e a3 hs3)) hc3 («tri:UC1_9c.4» e a4 hs4)) hc4 («tri:UC1_9c.5» e a5 hs5)) hc5 («tri:UC1_9c.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:UC1_10.1» (e : Env) (a : Occurrence) (h : «sem:UC1_10.1» e a) :
    Triple («UC1_10.1/Q» e) a («UC1_10.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_10.2» (e : Env) (a : Occurrence) (h : «sem:UC1_10.2» e a) :
    Triple («UC1_10.1/Q» e) a («UC1_10.2/Q» e) :=
  reduce_assignment h (fun t h => («UC1_10.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_10.3» (e : Env) (a : Occurrence) (h : «sem:UC1_10.3» e a) :
    Triple («UC1_10.2/Q» e) a («UC1_10.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_10.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_10.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_10.4» (e : Env) (a : Occurrence) (h : «sem:UC1_10.4» e a) :
    Triple («UC1_10.2/Q» e) a («UC1_10.4/Q» e) :=
  reduce_assignment h (fun t h => («UC1_10.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_10.5» (e : Env) (a : Occurrence) (h : «sem:UC1_10.5» e a) :
    Triple («UC1_10.4/Q» e) a («UC1_10.4/Q» e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun _ h => h)).1

theorem «tri:UC1_10.6» (e : Env) (a : Occurrence) (h : «sem:UC1_10.6» e a) :
    Triple («UC1_10.4/Q» e) a («UC1_10.6/Q» e) :=
  reduce_assignment h (fun t h => («UC1_10.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_10.7» (e : Env) (a : Occurrence) (h : «sem:UC1_10.7» e a) :
    Triple («UC1_10.6/Q» e) a (M_UC1_10_display_insert_vial e) :=
  (reduce_send_event_port (M := («UC1_10.6/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_10.7.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_10» (e : Env) (a : Occurrence) (h : «sem:UC1_10» e a) :
    Triple («UC1_10.1/Q» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_step (span_one («tri:UC1_10.1» e a1 hs1)) hc1 («tri:UC1_10.2» e a2 hs2)) hc2 («tri:UC1_10.3» e a3 hs3)) hc3 («tri:UC1_10.4» e a4 hs4)) hc4 («tri:UC1_10.5» e a5 hs5)) hc5 («tri:UC1_10.6» e a6 hs6)) hc6 («tri:UC1_10.7» e a7 hs7))
       hd (fun _ h => h)

theorem «tri:UC1_11.1» (e : Env) (a : Occurrence) (h : «sem:UC1_11.1» e a) :
    Triple («UC1_11.1/W» e) a («UC1_11.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:UC1_11.2» (e : Env) (a : Occurrence) (h : «sem:UC1_11.2» e a) :
    Triple («UC1_11.1/Q» e) a («UC1_11.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_11.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_11.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_11.3» (e : Env) (a : Occurrence) (h : «sem:UC1_11.3» e a) :
    Triple («UC1_11.1/Q» e) a («UC1_11.3/Q» e) :=
  reduce_assignment h (fun t h => («UC1_11.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_11.4» (e : Env) (a : Occurrence) (h : «sem:UC1_11.4» e a) :
    Triple («UC1_11.3/Q» e) a (M_UC1_10_display_insert_vial e) :=
  (reduce_send_event_port (M := («UC1_11.3/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_11.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_11» (e : Env) (a : Occurrence) (h : «sem:UC1_11» e a) :
    Triple («UC1_11.1/W» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_one («tri:UC1_11.1» e a1 hs1)) hc1 («tri:UC1_11.2» e a2 hs2)) hc2 («tri:UC1_11.3» e a3 hs3)) hc3 («tri:UC1_11.4» e a4 hs4))
       hd (fun _ h => h)

theorem «tri:UC1_12.1» (e : Env) (a : Occurrence) (h : «sem:UC1_12.1» e a) :
    Triple («UC1_12.1/Q» e) a («UC1_12.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_12.2» (e : Env) (a : Occurrence) (h : «sem:UC1_12.2» e a) :
    Triple («UC1_12.1/Q» e) a («UC1_12.2/Q» e) :=
  reduce_assignment h (fun t h => («UC1_12.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_12.3» (e : Env) (a : Occurrence) (h : «sem:UC1_12.3» e a) :
    Triple («UC1_12.2/Q» e) a («UC1_12.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_12.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_12.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_12.4» (e : Env) (a : Occurrence) (h : «sem:UC1_12.4» e a) :
    Triple («UC1_12.2/Q» e) a («UC1_12.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_12.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_12.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_12.5» (e : Env) (a : Occurrence) (h : «sem:UC1_12.5» e a) :
    Triple («UC1_12.2/Q» e) a («UC1_12.5/Q» e) :=
  reduce_assignment h (fun t h => («UC1_12.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_12.6» (e : Env) (a : Occurrence) (h : «sem:UC1_12.6» e a) :
    Triple («UC1_12.5/Q» e) a (M_UC1_10_display_insert_vial e) :=
  (reduce_send_event_port (M := («UC1_12.5/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_12.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_12» (e : Env) (a : Occurrence) (h : «sem:UC1_12» e a) :
    Triple («UC1_12.1/Q» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:UC1_12.1» e a1 hs1)) hc1 («tri:UC1_12.2» e a2 hs2)) hc2 («tri:UC1_12.3» e a3 hs3)) hc3 («tri:UC1_12.4» e a4 hs4)) hc4 («tri:UC1_12.5» e a5 hs5)) hc5 («tri:UC1_12.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:UC1_13.1» (e : Env) (a : Occurrence) (h : «sem:UC1_13.1» e a) :
    Triple («UC1_13.1/Q» e) a («UC1_13.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_13.2» (e : Env) (a : Occurrence) (h : «sem:UC1_13.2» e a) :
    Triple («UC1_13.1/Q» e) a («UC1_13.2/Q» e) :=
  reduce_assignment h (fun t h => («UC1_13.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_13.3» (e : Env) (a : Occurrence) (h : «sem:UC1_13.3» e a) :
    Triple («UC1_13.2/Q» e) a («UC1_13.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_13.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_13.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_13.4» (e : Env) (a : Occurrence) (h : «sem:UC1_13.4» e a) :
    Triple («UC1_13.2/Q» e) a («UC1_13.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_13.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_13.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_13.5» (e : Env) (a : Occurrence) (h : «sem:UC1_13.5» e a) :
    Triple («UC1_13.2/Q» e) a («UC1_13.5/Q» e) :=
  reduce_assignment h (fun t h => («UC1_13.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_13.6» (e : Env) (a : Occurrence) (h : «sem:UC1_13.6» e a) :
    Triple («UC1_13.5/Q» e) a (M_UC1_10_display_insert_vial e) :=
  (reduce_send_event_port (M := («UC1_13.5/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_13.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_13» (e : Env) (a : Occurrence) (h : «sem:UC1_13» e a) :
    Triple («UC1_13.1/Q» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_step (span_one («tri:UC1_13.1» e a1 hs1)) hc1 («tri:UC1_13.2» e a2 hs2)) hc2 («tri:UC1_13.3» e a3 hs3)) hc3 («tri:UC1_13.4» e a4 hs4)) hc4 («tri:UC1_13.5» e a5 hs5)) hc5 («tri:UC1_13.6» e a6 hs6))
       hd (fun _ h => h)

theorem «tri:EC6.1» (e : Env) (a : Occurrence) (h : «sem:EC6.1» e a) :
    Triple («EC6.1/W» e) a («EC6.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:EC6.2» (e : Env) (a : Occurrence) (h : «sem:EC6.2» e a) :
    Triple («EC6.1/Q» e) a («EC6.1/Q» e) :=
  (reduce_send_event_port (M := («EC6.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC6.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC6.3» (e : Env) (a : Occurrence) (h : «sem:EC6.3» e a) :
    Triple («EC6.1/Q» e) a («EC6.1/Q» e) :=
  (reduce_send_event_port (M := («EC6.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC6.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC6.4» (e : Env) (a : Occurrence) (h : «sem:EC6.4» e a) :
    Triple («EC6.1/Q» e) a («EC6.1/Q» e) :=
  (reduce_send_event_port (M := («EC6.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC6.4.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC6.5» (e : Env) (a : Occurrence) (h : «sem:EC6.5» e a) :
    Triple («EC6.1/Q» e) a («EC6.5/Q» e) :=
  reduce_assignment h (fun t h => («EC6.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC6.6» (e : Env) (a : Occurrence) (h : «sem:EC6.6» e a) :
    Triple («EC6.5/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC6» (e : Env) (a : Occurrence) (h : «sem:EC6» e a) :
    Triple («EC6.1/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC6a_stop_button_pressed.1» (e : Env) (a : Occurrence) (h : «sem:EC6a_stop_button_pressed.1» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC6a_stop_button_pressed.2» (e : Env) (a : Occurrence) (h : «sem:EC6a_stop_button_pressed.2» e a) :
    Triple («UC1_2.1/Q» e) a («EC17a_stop_button_pressed.2/Q» e) :=
  reduce_assignment h (fun t h => («EC6a_stop_button_pressed.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC6a_stop_button_pressed.3» (e : Env) (a : Occurrence) (h : «sem:EC6a_stop_button_pressed.3» e a) :
    Triple («EC17a_stop_button_pressed.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC6a_stop_button_pressed» (e : Env) (a : Occurrence) (h : «sem:EC6a_stop_button_pressed» e a) :
    Triple («UC1_2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC6a_timeout.1» (e : Env) (a : Occurrence) (h : «sem:EC6a_timeout.1» e a) :
    Triple («EC4a.3/W» e) a («EC4a.3/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:EC6a_timeout.2» (e : Env) (a : Occurrence) (h : «sem:EC6a_timeout.2» e a) :
    Triple («EC4a.3/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC6a_timeout» (e : Env) (a : Occurrence) (h : «sem:EC6a_timeout» e a) :
    Triple («EC4a.3/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_15.1» (e : Env) (a : Occurrence) (h : «sem:UC1_15.1» e a) :
    Triple («UC1_12.1/Q» e) a («UC1_12.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_15.2» (e : Env) (a : Occurrence) (h : «sem:UC1_15.2» e a) :
    Triple («UC1_12.1/Q» e) a («UC1_12.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_12.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_15.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_15.3» (e : Env) (a : Occurrence) (h : «sem:UC1_15.3» e a) :
    Triple («UC1_12.1/Q» e) a («UC1_15.3/Q» e) :=
  reduce_assignment h (fun t h => («UC1_15.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_15.4» (e : Env) (a : Occurrence) (h : «sem:UC1_15.4» e a) :
    Triple («UC1_15.3/Q» e) a (M_UC1_10_display_insert_vial e) :=
  (reduce_send_event_port (M := («UC1_15.3/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_15.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_15» (e : Env) (a : Occurrence) (h : «sem:UC1_15» e a) :
    Triple («UC1_12.1/Q» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_one («tri:UC1_15.1» e a1 hs1)) hc1 («tri:UC1_15.2» e a2 hs2)) hc2 («tri:UC1_15.3» e a3 hs3)) hc3 («tri:UC1_15.4» e a4 hs4))
       hd (fun _ h => h)

theorem «tri:EC24_wristband_pause.1» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_pause.1» e a) :
    Triple («EC24_wristband_pause.1/W» e) a («EC24_wristband_pause.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:EC24_wristband_pause.2» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_pause.2» e a) :
    Triple («EC24_wristband_pause.1/Q» e) a («EC24_wristband_pause.1/Q» e) :=
  (reduce_send_event_port (M := («EC24_wristband_pause.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_wristband_pause.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_wristband_pause.3» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_pause.3» e a) :
    Triple («EC24_wristband_pause.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC24_wristband_pause» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_pause» e a) :
    Triple («EC24_wristband_pause.1/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC24_wristband_resume.1» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_resume.1» e a) :
    Triple («UC1_4.1/Q» e) a («UC1_4.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC24_wristband_resume.2» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_resume.2» e a) :
    Triple («UC1_4.1/Q» e) a («UC1_4.2/Q» e) :=
  reduce_assignment h (fun t h => («EC24_wristband_resume.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC24_wristband_resume.3» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_resume.3» e a) :
    Triple («UC1_4.2/Q» e) a («UC1_4.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_4.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_wristband_resume.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_wristband_resume.4» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_resume.4» e a) :
    Triple («UC1_4.2/Q» e) a («UC1_4.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_4.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_wristband_resume.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_wristband_resume.5» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_resume.5» e a) :
    Triple («UC1_4.2/Q» e) a («EC24_wristband_resume.5/Q» e) :=
  reduce_assignment h (fun t h => («EC24_wristband_resume.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC24_wristband_resume.6» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_resume.6» e a) :
    Triple («EC24_wristband_resume.5/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC24_wristband_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_resume» e a) :
    Triple («UC1_4.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC24_wristband_scan» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_scan» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC24_wristband_fail» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_fail» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC24_label_pause.1» (e : Env) (a : Occurrence) (h : «sem:EC24_label_pause.1» e a) :
    Triple («EC24_wristband_pause.1/W» e) a («EC24_wristband_pause.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:EC24_label_pause.2» (e : Env) (a : Occurrence) (h : «sem:EC24_label_pause.2» e a) :
    Triple («EC24_wristband_pause.1/Q» e) a («EC24_wristband_pause.1/Q» e) :=
  (reduce_send_event_port (M := («EC24_wristband_pause.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_label_pause.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_label_pause.3» (e : Env) (a : Occurrence) (h : «sem:EC24_label_pause.3» e a) :
    Triple («EC24_wristband_pause.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC24_label_pause» (e : Env) (a : Occurrence) (h : «sem:EC24_label_pause» e a) :
    Triple («EC24_wristband_pause.1/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC24_label_resume.1» (e : Env) (a : Occurrence) (h : «sem:EC24_label_resume.1» e a) :
    Triple («UC1_4.1/Q» e) a («UC1_4.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC24_label_resume.2» (e : Env) (a : Occurrence) (h : «sem:EC24_label_resume.2» e a) :
    Triple («UC1_4.1/Q» e) a («UC1_6.2/Q» e) :=
  reduce_assignment h (fun t h => («EC24_label_resume.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC24_label_resume.3» (e : Env) (a : Occurrence) (h : «sem:EC24_label_resume.3» e a) :
    Triple («UC1_6.2/Q» e) a («UC1_6.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_6.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_label_resume.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_label_resume.4» (e : Env) (a : Occurrence) (h : «sem:EC24_label_resume.4» e a) :
    Triple («UC1_6.2/Q» e) a («UC1_6.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_6.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_label_resume.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_label_resume.5» (e : Env) (a : Occurrence) (h : «sem:EC24_label_resume.5» e a) :
    Triple («UC1_6.2/Q» e) a («EC24_wristband_resume.5/Q» e) :=
  reduce_assignment h (fun t h => («EC24_label_resume.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC24_label_resume.6» (e : Env) (a : Occurrence) (h : «sem:EC24_label_resume.6» e a) :
    Triple («EC24_wristband_resume.5/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC24_label_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_label_resume» e a) :
    Triple («UC1_4.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC24_label_scan» (e : Env) (a : Occurrence) (h : «sem:EC24_label_scan» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC24_label_fail» (e : Env) (a : Occurrence) (h : «sem:EC24_label_fail» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC24_check_pause.1» (e : Env) (a : Occurrence) (h : «sem:EC24_check_pause.1» e a) :
    Triple («EC24_wristband_pause.1/W» e) a («EC24_wristband_pause.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:EC24_check_pause.2» (e : Env) (a : Occurrence) (h : «sem:EC24_check_pause.2» e a) :
    Triple («EC24_wristband_pause.1/Q» e) a («EC24_wristband_pause.1/Q» e) :=
  (reduce_send_event_port (M := («EC24_wristband_pause.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_check_pause.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_check_pause.3» (e : Env) (a : Occurrence) (h : «sem:EC24_check_pause.3» e a) :
    Triple («EC24_wristband_pause.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC24_check_pause» (e : Env) (a : Occurrence) (h : «sem:EC24_check_pause» e a) :
    Triple («EC24_wristband_pause.1/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC24_check_resume.1» (e : Env) (a : Occurrence) (h : «sem:EC24_check_resume.1» e a) :
    Triple («UC1_4.1/Q» e) a («UC1_4.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC24_check_resume.2» (e : Env) (a : Occurrence) (h : «sem:EC24_check_resume.2» e a) :
    Triple («UC1_4.1/Q» e) a («UC1_4.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_4.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_check_resume.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_check_resume.3» (e : Env) (a : Occurrence) (h : «sem:EC24_check_resume.3» e a) :
    Triple («UC1_4.1/Q» e) a («EC24_wristband_resume.5/Q» e) :=
  reduce_assignment h (fun t h => («EC24_check_resume.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC24_check_resume.4» (e : Env) (a : Occurrence) (h : «sem:EC24_check_resume.4» e a) :
    Triple («EC24_wristband_resume.5/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC24_check_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_check_resume» e a) :
    Triple («UC1_4.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC24_vial_pause.1» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_pause.1» e a) :
    Triple («EC24_vial_pause.1/W» e) a («EC24_vial_pause.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:EC24_vial_pause.2» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_pause.2» e a) :
    Triple («EC24_vial_pause.1/Q» e) a («EC24_vial_pause.2/Q» e) :=
  (reduce_send_event_port (M := («EC24_vial_pause.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_vial_pause.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_vial_pause.3» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_pause.3» e a) :
    Triple («EC24_vial_pause.2/Q» e) a (M_UC1_10_display_insert_vial e) :=
  (reduce_send_event_port (M := («EC24_vial_pause.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_vial_pause.3.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_vial_pause» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_pause» e a) :
    Triple («EC24_vial_pause.1/W» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_one («tri:EC24_vial_pause.1» e a1 hs1)) hc1 («tri:EC24_vial_pause.2» e a2 hs2)) hc2 («tri:EC24_vial_pause.3» e a3 hs3))
       hd (fun _ h => h)

theorem «tri:EC24_vial_resume.1» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_resume.1» e a) :
    Triple («EC24_vial_resume.1/Q» e) a («EC24_vial_resume.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC24_vial_resume.2» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_resume.2» e a) :
    Triple («EC24_vial_resume.1/Q» e) a («UC1_9c.2/Q» e) :=
  reduce_assignment h (fun t h => («EC24_vial_resume.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC24_vial_resume.3» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_resume.3» e a) :
    Triple («UC1_9c.2/Q» e) a («UC1_9c.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_9c.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_vial_resume.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_vial_resume.4» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_resume.4» e a) :
    Triple («UC1_9c.2/Q» e) a («EC24_vial_resume.4/Q» e) :=
  reduce_assignment h (fun t h => («EC24_vial_resume.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC24_vial_resume.5» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_resume.5» e a) :
    Triple («EC24_vial_resume.4/Q» e) a (M_UC1_10_display_insert_vial e) :=
  (reduce_send_event_port (M := («EC24_vial_resume.4/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_vial_resume.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_vial_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_resume» e a) :
    Triple («EC24_vial_resume.1/Q» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_one («tri:EC24_vial_resume.1» e a1 hs1)) hc1 («tri:EC24_vial_resume.2» e a2 hs2)) hc2 («tri:EC24_vial_resume.3» e a3 hs3)) hc3 («tri:EC24_vial_resume.4» e a4 hs4)) hc4 («tri:EC24_vial_resume.5» e a5 hs5))
       hd (fun _ h => h)

theorem «tri:EC24_vial_door.1» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_door.1» e a) :
    Triple («UC1_10.1/Q» e) a («UC1_10.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC24_vial_door» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_door» e a) :
    Triple («UC1_10.1/Q» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:EC24_vial_door.1» e a1 hs1))
       hd (fun t h => («EC24_vial_door.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC24_prime_pause.1» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_pause.1» e a) :
    Triple («EC24_vial_pause.1/W» e) a («EC24_vial_pause.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:EC24_prime_pause.2» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_pause.2» e a) :
    Triple («EC24_vial_pause.1/Q» e) a («EC24_vial_pause.2/Q» e) :=
  (reduce_send_event_port (M := («EC24_vial_pause.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_prime_pause.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_prime_pause.3» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_pause.3» e a) :
    Triple («EC24_vial_pause.2/Q» e) a (M_UC1_10_display_insert_vial e) :=
  (reduce_send_event_port (M := («EC24_vial_pause.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_prime_pause.3.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_prime_pause» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_pause» e a) :
    Triple («EC24_vial_pause.1/W» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_one («tri:EC24_prime_pause.1» e a1 hs1)) hc1 («tri:EC24_prime_pause.2» e a2 hs2)) hc2 («tri:EC24_prime_pause.3» e a3 hs3))
       hd (fun _ h => h)

theorem «tri:EC24_prime_resume.1» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_resume.1» e a) :
    Triple («EC24_vial_resume.1/Q» e) a («EC24_vial_resume.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC24_prime_resume.2» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_resume.2» e a) :
    Triple («EC24_vial_resume.1/Q» e) a («UC1_11.1/Q» e) :=
  reduce_assignment h (fun t h => («EC24_prime_resume.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC24_prime_resume.3» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_resume.3» e a) :
    Triple («UC1_11.1/Q» e) a («UC1_11.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_11.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_prime_resume.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_prime_resume.4» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_resume.4» e a) :
    Triple («UC1_11.1/Q» e) a («EC24_vial_resume.4/Q» e) :=
  reduce_assignment h (fun t h => («EC24_prime_resume.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC24_prime_resume.5» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_resume.5» e a) :
    Triple («EC24_vial_resume.4/Q» e) a (M_UC1_10_display_insert_vial e) :=
  (reduce_send_event_port (M := («EC24_vial_resume.4/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_prime_resume.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_prime_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_resume» e a) :
    Triple («EC24_vial_resume.1/Q» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_one («tri:EC24_prime_resume.1» e a1 hs1)) hc1 («tri:EC24_prime_resume.2» e a2 hs2)) hc2 («tri:EC24_prime_resume.3» e a3 hs3)) hc3 («tri:EC24_prime_resume.4» e a4 hs4)) hc4 («tri:EC24_prime_resume.5» e a5 hs5))
       hd (fun _ h => h)

theorem «tri:EC24_prime_start.1» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_start.1» e a) :
    Triple («UC1_12.1/Q» e) a («UC1_12.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC24_prime_start» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_start» e a) :
    Triple («UC1_12.1/Q» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:EC24_prime_start.1» e a1 hs1))
       hd (fun t h => («EC24_prime_start.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC24_needle_pause.1» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_pause.1» e a) :
    Triple («EC24_vial_pause.1/W» e) a («EC24_vial_pause.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:EC24_needle_pause.2» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_pause.2» e a) :
    Triple («EC24_vial_pause.1/Q» e) a («EC24_vial_pause.2/Q» e) :=
  (reduce_send_event_port (M := («EC24_vial_pause.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_needle_pause.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_needle_pause.3» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_pause.3» e a) :
    Triple («EC24_vial_pause.2/Q» e) a (M_UC1_10_display_insert_vial e) :=
  (reduce_send_event_port (M := («EC24_vial_pause.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_needle_pause.3.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_needle_pause» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_pause» e a) :
    Triple («EC24_vial_pause.1/W» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_one («tri:EC24_needle_pause.1» e a1 hs1)) hc1 («tri:EC24_needle_pause.2» e a2 hs2)) hc2 («tri:EC24_needle_pause.3» e a3 hs3))
       hd (fun _ h => h)

theorem «tri:EC24_needle_resume.1» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_resume.1» e a) :
    Triple («EC24_vial_resume.1/Q» e) a («EC24_vial_resume.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC24_needle_resume.2» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_resume.2» e a) :
    Triple («EC24_vial_resume.1/Q» e) a («UC1_13.2/Q» e) :=
  reduce_assignment h (fun t h => («EC24_needle_resume.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC24_needle_resume.3» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_resume.3» e a) :
    Triple («UC1_13.2/Q» e) a («UC1_13.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_13.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_needle_resume.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_needle_resume.4» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_resume.4» e a) :
    Triple («UC1_13.2/Q» e) a («EC24_vial_resume.4/Q» e) :=
  reduce_assignment h (fun t h => («EC24_needle_resume.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC24_needle_resume.5» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_resume.5» e a) :
    Triple («EC24_vial_resume.4/Q» e) a (M_UC1_10_display_insert_vial e) :=
  (reduce_send_event_port (M := («EC24_vial_resume.4/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_needle_resume.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_needle_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_resume» e a) :
    Triple («EC24_vial_resume.1/Q» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_step (span_one («tri:EC24_needle_resume.1» e a1 hs1)) hc1 («tri:EC24_needle_resume.2» e a2 hs2)) hc2 («tri:EC24_needle_resume.3» e a3 hs3)) hc3 («tri:EC24_needle_resume.4» e a4 hs4)) hc4 («tri:EC24_needle_resume.5» e a5 hs5))
       hd (fun _ h => h)

theorem «tri:EC24_needle_start.1» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_start.1» e a) :
    Triple («UC1_12.1/Q» e) a («UC1_12.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC24_needle_start» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_start» e a) :
    Triple («UC1_12.1/Q» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:EC24_needle_start.1» e a1 hs1))
       hd (fun t h => («EC24_needle_start.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC24_check_okay.1» (e : Env) (a : Occurrence) (h : «sem:EC24_check_okay.1» e a) :
    Triple («UC1_9c.1/Q» e) a («UC1_9c.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC24_check_okay.2» (e : Env) (a : Occurrence) (h : «sem:EC24_check_okay.2» e a) :
    Triple («UC1_9c.1/Q» e) a («UC1_9c.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_9c.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_check_okay.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_check_okay.3» (e : Env) (a : Occurrence) (h : «sem:EC24_check_okay.3» e a) :
    Triple («UC1_9c.1/Q» e) a («UC1_9c.5/Q» e) :=
  reduce_assignment h (fun t h => («EC24_check_okay.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC24_check_okay.4» (e : Env) (a : Occurrence) (h : «sem:EC24_check_okay.4» e a) :
    Triple («UC1_9c.5/Q» e) a (M_UC1_10_display_insert_vial e) :=
  (reduce_send_event_port (M := («UC1_9c.5/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC24_check_okay.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC24_check_okay» (e : Env) (a : Occurrence) (h : «sem:EC24_check_okay» e a) :
    Triple («UC1_9c.1/Q» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_one («tri:EC24_check_okay.1» e a1 hs1)) hc1 («tri:EC24_check_okay.2» e a2 hs2)) hc2 («tri:EC24_check_okay.3» e a3 hs3)) hc3 («tri:EC24_check_okay.4» e a4 hs4))
       hd (fun _ h => h)

theorem «tri:UC1_16.1» (e : Env) (a : Occurrence) (h : «sem:UC1_16.1» e a) :
    Triple («UC1_13.1/Q» e) a («UC1_13.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_16.2» (e : Env) (a : Occurrence) (h : «sem:UC1_16.2» e a) :
    Triple («UC1_13.1/Q» e) a («UC1_13.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_13.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_16.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_16.3» (e : Env) (a : Occurrence) (h : «sem:UC1_16.3» e a) :
    Triple («UC1_13.1/Q» e) a («UC1_16.3/Q» e) :=
  reduce_assignment h (fun t h => («UC1_16.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_16.4» (e : Env) (a : Occurrence) (h : «sem:UC1_16.4» e a) :
    Triple («UC1_16.3/Q» e) a (M_UC1_10_display_insert_vial e) :=
  (reduce_send_event_port (M := («UC1_16.3/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_16.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_16» (e : Env) (a : Occurrence) (h : «sem:UC1_16» e a) :
    Triple («UC1_13.1/Q» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_one («tri:UC1_16.1» e a1 hs1)) hc1 («tri:UC1_16.2» e a2 hs2)) hc2 («tri:UC1_16.3» e a3 hs3)) hc3 («tri:UC1_16.4» e a4 hs4))
       hd (fun _ h => h)

theorem «tri:UC7.1» (e : Env) (a : Occurrence) (h : «sem:UC7.1» e a) :
    Triple («UC1_12.1/Q» e) a («UC1_12.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC7.2» (e : Env) (a : Occurrence) (h : «sem:UC7.2» e a) :
    Triple («UC1_12.1/Q» e) a («UC1_12.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_12.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC7.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC7.3» (e : Env) (a : Occurrence) (h : «sem:UC7.3» e a) :
    Triple («UC1_12.1/Q» e) a («UC7.3/Q» e) :=
  reduce_assignment h (fun t h => («UC7.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC7.4» (e : Env) (a : Occurrence) (h : «sem:UC7.4» e a) :
    Triple («UC7.3/Q» e) a (M_UC1_10_display_insert_vial e) :=
  (reduce_send_event_port (M := («UC7.3/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC7.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC7» (e : Env) (a : Occurrence) (h : «sem:UC7» e a) :
    Triple («UC1_12.1/Q» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_one («tri:UC7.1» e a1 hs1)) hc1 («tri:UC7.2» e a2 hs2)) hc2 («tri:UC7.3» e a3 hs3)) hc3 («tri:UC7.4» e a4 hs4))
       hd (fun _ h => h)

theorem «tri:UC5.1» (e : Env) (a : Occurrence) (h : «sem:UC5.1» e a) :
    Triple («UC1_12.1/Q» e) a («UC1_12.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC5.2» (e : Env) (a : Occurrence) (h : «sem:UC5.2» e a) :
    Triple («UC1_12.1/Q» e) a («UC1_12.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_12.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC5.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC5.3» (e : Env) (a : Occurrence) (h : «sem:UC5.3» e a) :
    Triple («UC1_12.1/Q» e) a («UC5.3/Q» e) :=
  reduce_assignment h (fun t h => («UC5.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC5.4» (e : Env) (a : Occurrence) (h : «sem:UC5.4» e a) :
    Triple («UC5.3/Q» e) a (M_UC1_10_display_insert_vial e) :=
  (reduce_send_event_port (M := («UC5.3/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC5.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC5» (e : Env) (a : Occurrence) (h : «sem:UC5» e a) :
    Triple («UC1_12.1/Q» e) a (M_UC1_10_display_insert_vial e) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_step (span_step (span_one («tri:UC5.1» e a1 hs1)) hc1 («tri:UC5.2» e a2 hs2)) hc2 («tri:UC5.3» e a3 hs3)) hc3 («tri:UC5.4» e a4 hs4))
       hd (fun _ h => h)

theorem «tri:EC20.1» (e : Env) (a : Occurrence) (h : «sem:EC20.1» e a) :
    Triple («EC20.1/Q» e) a («EC20.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC20.2» (e : Env) (a : Occurrence) (h : «sem:EC20.2» e a) :
    Triple («EC20.1/Q» e) a («EC20.2/Q» e) :=
  reduce_assignment h (fun t h => («EC20.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC20.3» (e : Env) (a : Occurrence) (h : «sem:EC20.3» e a) :
    Triple («EC20.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC20» (e : Env) (a : Occurrence) (h : «sem:EC20» e a) :
    Triple («EC20.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC21.1» (e : Env) (a : Occurrence) (h : «sem:EC21.1» e a) :
    Triple («EC21.1/Q» e) a («EC21.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC21.2» (e : Env) (a : Occurrence) (h : «sem:EC21.2» e a) :
    Triple («EC21.1/Q» e) a («EC21.2/Q» e) :=
  reduce_assignment h (fun t h => («EC21.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC21.3» (e : Env) (a : Occurrence) (h : «sem:EC21.3» e a) :
    Triple («EC21.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC21» (e : Env) (a : Occurrence) (h : «sem:EC21» e a) :
    Triple («EC21.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC13.1» (e : Env) (a : Occurrence) (h : «sem:EC13.1» e a) :
    Triple («EC13.1/Q» e) a («EC13.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC13.2» (e : Env) (a : Occurrence) (h : «sem:EC13.2» e a) :
    Triple («EC13.1/Q» e) a («EC13.2/Q» e) :=
  reduce_assignment h (fun t h => («EC13.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC13.3» (e : Env) (a : Occurrence) (h : «sem:EC13.3» e a) :
    Triple («EC13.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC13» (e : Env) (a : Occurrence) (h : «sem:EC13» e a) :
    Triple («EC13.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC13_stop.1» (e : Env) (a : Occurrence) (h : «sem:EC13_stop.1» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC13_stop.2» (e : Env) (a : Occurrence) (h : «sem:EC13_stop.2» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_2.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC13_stop.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC13_stop.3» (e : Env) (a : Occurrence) (h : «sem:EC13_stop.3» e a) :
    Triple («UC1_2.1/Q» e) a («EC13_stop.3/Q» e) :=
  reduce_assignment h (fun t h => («EC13_stop.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC13_stop.4» (e : Env) (a : Occurrence) (h : «sem:EC13_stop.4» e a) :
    Triple («EC13_stop.3/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC13_stop» (e : Env) (a : Occurrence) (h : «sem:EC13_stop» e a) :
    Triple («UC1_2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC13_start.1» (e : Env) (a : Occurrence) (h : «sem:EC13_start.1» e a) :
    Triple («EC13_start.1/Q» e) a («EC13_start.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC13_start.2» (e : Env) (a : Occurrence) (h : «sem:EC13_start.2» e a) :
    Triple («EC13_start.1/Q» e) a («EC13_start.2/Q» e) :=
  reduce_assignment h (fun t h => («EC13_start.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC13_start.3» (e : Env) (a : Occurrence) (h : «sem:EC13_start.3» e a) :
    Triple («EC13_start.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC13_start» (e : Env) (a : Occurrence) (h : «sem:EC13_start» e a) :
    Triple («EC13_start.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC13_low.1» (e : Env) (a : Occurrence) (h : «sem:EC13_low.1» e a) :
    Triple («EC20.1/Q» e) a («EC20.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC13_low.2» (e : Env) (a : Occurrence) (h : «sem:EC13_low.2» e a) :
    Triple («EC20.1/Q» e) a («EC20.2/Q» e) :=
  reduce_assignment h (fun t h => («EC13_low.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC13_low.3» (e : Env) (a : Occurrence) (h : «sem:EC13_low.3» e a) :
    Triple («EC20.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC13_low» (e : Env) (a : Occurrence) (h : «sem:EC13_low» e a) :
    Triple («EC20.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC13_empty.1» (e : Env) (a : Occurrence) (h : «sem:EC13_empty.1» e a) :
    Triple («EC21.1/Q» e) a («EC21.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC13_empty.2» (e : Env) (a : Occurrence) (h : «sem:EC13_empty.2» e a) :
    Triple («EC21.1/Q» e) a («EC21.2/Q» e) :=
  reduce_assignment h (fun t h => («EC13_empty.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC13_empty.3» (e : Env) (a : Occurrence) (h : «sem:EC13_empty.3» e a) :
    Triple («EC21.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC13_empty» (e : Env) (a : Occurrence) (h : «sem:EC13_empty» e a) :
    Triple («EC21.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC13_after_stop.1» (e : Env) (a : Occurrence) (h : «sem:EC13_after_stop.1» e a) :
    Triple («EC13.1/Q» e) a («EC13.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC13_after_stop.2» (e : Env) (a : Occurrence) (h : «sem:EC13_after_stop.2» e a) :
    Triple («EC13.1/Q» e) a («EC13.2/Q» e) :=
  reduce_assignment h (fun t h => («EC13_after_stop.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC13_after_stop.3» (e : Env) (a : Occurrence) (h : «sem:EC13_after_stop.3» e a) :
    Triple («EC13.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC13_after_stop» (e : Env) (a : Occurrence) (h : «sem:EC13_after_stop» e a) :
    Triple («EC13.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC13_halt.1» (e : Env) (a : Occurrence) (h : «sem:EC13_halt.1» e a) :
    Triple («EC13_halt.1/Q» e) a («EC13_halt.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC13_halt.2» (e : Env) (a : Occurrence) (h : «sem:EC13_halt.2» e a) :
    Triple («EC13_halt.1/Q» e) a («EC13_halt.2/Q» e) :=
  reduce_assignment h (fun t h => («EC13_halt.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC13_halt.3» (e : Env) (a : Occurrence) (h : «sem:EC13_halt.3» e a) :
    Triple («EC13_halt.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC13_halt» (e : Env) (a : Occurrence) (h : «sem:EC13_halt» e a) :
    Triple («EC13_halt.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC20_stop.1» (e : Env) (a : Occurrence) (h : «sem:EC20_stop.1» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC20_stop.2» (e : Env) (a : Occurrence) (h : «sem:EC20_stop.2» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_2.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («EC20_stop.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:EC20_stop.3» (e : Env) (a : Occurrence) (h : «sem:EC20_stop.3» e a) :
    Triple («UC1_2.1/Q» e) a («EC13_stop.3/Q» e) :=
  reduce_assignment h (fun t h => («EC20_stop.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC20_stop.4» (e : Env) (a : Occurrence) (h : «sem:EC20_stop.4» e a) :
    Triple («EC13_stop.3/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC20_stop» (e : Env) (a : Occurrence) (h : «sem:EC20_stop» e a) :
    Triple («UC1_2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC20_start.1» (e : Env) (a : Occurrence) (h : «sem:EC20_start.1» e a) :
    Triple («EC13_start.1/Q» e) a («EC13_start.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC20_start.2» (e : Env) (a : Occurrence) (h : «sem:EC20_start.2» e a) :
    Triple («EC13_start.1/Q» e) a («EC13_start.2/Q» e) :=
  reduce_assignment h (fun t h => («EC20_start.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC20_start.3» (e : Env) (a : Occurrence) (h : «sem:EC20_start.3» e a) :
    Triple («EC13_start.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC20_start» (e : Env) (a : Occurrence) (h : «sem:EC20_start» e a) :
    Triple («EC13_start.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC20_empty.1» (e : Env) (a : Occurrence) (h : «sem:EC20_empty.1» e a) :
    Triple («EC21.1/Q» e) a («EC21.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC20_empty.2» (e : Env) (a : Occurrence) (h : «sem:EC20_empty.2» e a) :
    Triple («EC21.1/Q» e) a («EC21.2/Q» e) :=
  reduce_assignment h (fun t h => («EC20_empty.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC20_empty.3» (e : Env) (a : Occurrence) (h : «sem:EC20_empty.3» e a) :
    Triple («EC21.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC20_empty» (e : Env) (a : Occurrence) (h : «sem:EC20_empty» e a) :
    Triple («EC21.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC20_halt.1» (e : Env) (a : Occurrence) (h : «sem:EC20_halt.1» e a) :
    Triple («EC13_halt.1/Q» e) a («EC13_halt.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:EC20_halt.2» (e : Env) (a : Occurrence) (h : «sem:EC20_halt.2» e a) :
    Triple («EC13_halt.1/Q» e) a («EC13_halt.2/Q» e) :=
  reduce_assignment h (fun t h => («EC20_halt.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:EC20_halt.3» (e : Env) (a : Occurrence) (h : «sem:EC20_halt.3» e a) :
    Triple («EC13_halt.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:EC20_halt» (e : Env) (a : Occurrence) (h : «sem:EC20_halt» e a) :
    Triple («EC13_halt.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:KVO.1» (e : Env) (a : Occurrence) (h : «sem:KVO.1» e a) :
    Triple («KVO.1/Q» e) a («KVO.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:KVO.2» (e : Env) (a : Occurrence) (h : «sem:KVO.2» e a) :
    Triple («KVO.1/Q» e) a («KVO.2/Q» e) :=
  reduce_assignment h (fun t h => («KVO.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:KVO.3» (e : Env) (a : Occurrence) (h : «sem:KVO.3» e a) :
    Triple («KVO.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:KVO» (e : Env) (a : Occurrence) (h : «sem:KVO» e a) :
    Triple («KVO.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:KVO_stop.1» (e : Env) (a : Occurrence) (h : «sem:KVO_stop.1» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:KVO_stop.2» (e : Env) (a : Occurrence) (h : «sem:KVO_stop.2» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_2.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («KVO_stop.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:KVO_stop.3» (e : Env) (a : Occurrence) (h : «sem:KVO_stop.3» e a) :
    Triple («UC1_2.1/Q» e) a («EC13_stop.3/Q» e) :=
  reduce_assignment h (fun t h => («KVO_stop.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:KVO_stop.4» (e : Env) (a : Occurrence) (h : «sem:KVO_stop.4» e a) :
    Triple («EC13_stop.3/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:KVO_stop» (e : Env) (a : Occurrence) (h : «sem:KVO_stop» e a) :
    Triple («UC1_2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:KVO_start.1» (e : Env) (a : Occurrence) (h : «sem:KVO_start.1» e a) :
    Triple («EC13_start.1/Q» e) a («EC13_start.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:KVO_start.2» (e : Env) (a : Occurrence) (h : «sem:KVO_start.2» e a) :
    Triple («EC13_start.1/Q» e) a («EC13_start.2/Q» e) :=
  reduce_assignment h (fun t h => («KVO_start.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:KVO_start.3» (e : Env) (a : Occurrence) (h : «sem:KVO_start.3» e a) :
    Triple («EC13_start.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:KVO_start» (e : Env) (a : Occurrence) (h : «sem:KVO_start» e a) :
    Triple («EC13_start.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:KVO_low.1» (e : Env) (a : Occurrence) (h : «sem:KVO_low.1» e a) :
    Triple («EC20.1/Q» e) a («EC20.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:KVO_low.2» (e : Env) (a : Occurrence) (h : «sem:KVO_low.2» e a) :
    Triple («EC20.1/Q» e) a («EC20.2/Q» e) :=
  reduce_assignment h (fun t h => («KVO_low.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:KVO_low.3» (e : Env) (a : Occurrence) (h : «sem:KVO_low.3» e a) :
    Triple («EC20.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:KVO_low» (e : Env) (a : Occurrence) (h : «sem:KVO_low» e a) :
    Triple («EC20.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:KVO_empty.1» (e : Env) (a : Occurrence) (h : «sem:KVO_empty.1» e a) :
    Triple («EC21.1/Q» e) a («EC21.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:KVO_empty.2» (e : Env) (a : Occurrence) (h : «sem:KVO_empty.2» e a) :
    Triple («EC21.1/Q» e) a («EC21.2/Q» e) :=
  reduce_assignment h (fun t h => («KVO_empty.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:KVO_empty.3» (e : Env) (a : Occurrence) (h : «sem:KVO_empty.3» e a) :
    Triple («EC21.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:KVO_empty» (e : Env) (a : Occurrence) (h : «sem:KVO_empty» e a) :
    Triple («EC21.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:KVO_halt.1» (e : Env) (a : Occurrence) (h : «sem:KVO_halt.1» e a) :
    Triple («EC13_halt.1/Q» e) a («EC13_halt.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:KVO_halt.2» (e : Env) (a : Occurrence) (h : «sem:KVO_halt.2» e a) :
    Triple («EC13_halt.1/Q» e) a («EC13_halt.2/Q» e) :=
  reduce_assignment h (fun t h => («KVO_halt.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:KVO_halt.3» (e : Env) (a : Occurrence) (h : «sem:KVO_halt.3» e a) :
    Triple («EC13_halt.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:KVO_halt» (e : Env) (a : Occurrence) (h : «sem:KVO_halt» e a) :
    Triple («EC13_halt.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:KVO_after_stop.1» (e : Env) (a : Occurrence) (h : «sem:KVO_after_stop.1» e a) :
    Triple («KVO.1/Q» e) a («KVO.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:KVO_after_stop.2» (e : Env) (a : Occurrence) (h : «sem:KVO_after_stop.2» e a) :
    Triple («KVO.1/Q» e) a («KVO.2/Q» e) :=
  reduce_assignment h (fun t h => («KVO_after_stop.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:KVO_after_stop.3» (e : Env) (a : Occurrence) (h : «sem:KVO_after_stop.3» e a) :
    Triple («KVO.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:KVO_after_stop» (e : Env) (a : Occurrence) (h : «sem:KVO_after_stop» e a) :
    Triple («KVO.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:Halt.1» (e : Env) (a : Occurrence) (h : «sem:Halt.1» e a) :
    Triple («EC13_halt.1/Q» e) a («EC13_halt.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:Halt.2» (e : Env) (a : Occurrence) (h : «sem:Halt.2» e a) :
    Triple («EC13_halt.1/Q» e) a («EC13_halt.2/Q» e) :=
  reduce_assignment h (fun t h => («Halt.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:Halt.3» (e : Env) (a : Occurrence) (h : «sem:Halt.3» e a) :
    Triple («EC13_halt.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:Halt» (e : Env) (a : Occurrence) (h : «sem:Halt» e a) :
    Triple («EC13_halt.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:Halt_after_stop.1» (e : Env) (a : Occurrence) (h : «sem:Halt_after_stop.1» e a) :
    Triple («EC13_halt.1/Q» e) a («EC13_halt.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:Halt_after_stop.2» (e : Env) (a : Occurrence) (h : «sem:Halt_after_stop.2» e a) :
    Triple («EC13_halt.1/Q» e) a («EC13_halt.2/Q» e) :=
  reduce_assignment h (fun t h => («Halt_after_stop.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:Halt_after_stop.3» (e : Env) (a : Occurrence) (h : «sem:Halt_after_stop.3» e a) :
    Triple («EC13_halt.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:Halt_after_stop» (e : Env) (a : Occurrence) (h : «sem:Halt_after_stop» e a) :
    Triple («EC13_halt.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_17a.1» (e : Env) (a : Occurrence) (h : «sem:UC1_17a.1» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_17a.2» (e : Env) (a : Occurrence) (h : «sem:UC1_17a.2» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_17a.2/Q» e) :=
  reduce_assignment h (fun t h => («UC1_17a.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_17a.3» (e : Env) (a : Occurrence) (h : «sem:UC1_17a.3» e a) :
    Triple («UC1_17a.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_17a» (e : Env) (a : Occurrence) (h : «sem:UC1_17a» e a) :
    Triple («UC1_2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_17.1» (e : Env) (a : Occurrence) (h : «sem:UC1_17.1» e a) :
    Triple (fun _ => True) a («UC1_17.1/Q» e) :=
  reduce_assignment h (fun t h => («UC1_17.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t)))

theorem «tri:UC1_17.2» (e : Env) (a : Occurrence) (h : «sem:UC1_17.2» e a) :
    Triple («UC1_17.1/Q» e) a («UC1_17.1/Q» e) :=
  (reduce_send_event_port (M := («UC1_17.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_17.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_17.3» (e : Env) (a : Occurrence) (h : «sem:UC1_17.3» e a) :
    Triple («UC1_17.1/Q» e) a («UC1_1.3/Q» e) :=
  reduce_assignment h (fun t h => («UC1_17.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_17.4» (e : Env) (a : Occurrence) (h : «sem:UC1_17.4» e a) :
    Triple («UC1_1.3/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_17» (e : Env) (a : Occurrence) (h : «sem:UC1_17» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_18.1» (e : Env) (a : Occurrence) (h : «sem:UC1_18.1» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_18.2» (e : Env) (a : Occurrence) (h : «sem:UC1_18.2» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_18.2/Q» e) :=
  reduce_assignment h (fun t h => («UC1_18.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_18.3» (e : Env) (a : Occurrence) (h : «sem:UC1_18.3» e a) :
    Triple («UC1_18.2/Q» e) a («UC1_18.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_18.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_18.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_18.4» (e : Env) (a : Occurrence) (h : «sem:UC1_18.4» e a) :
    Triple («UC1_18.2/Q» e) a («UC1_1.5/Q» e) :=
  reduce_assignment h (fun t h => («UC1_18.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_18.5» (e : Env) (a : Occurrence) (h : «sem:UC1_18.5» e a) :
    Triple («UC1_1.5/Q» e) a («UC1_1.5/Q» e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun _ h => h)).1

theorem «tri:UC1_18.6» (e : Env) (a : Occurrence) (h : «sem:UC1_18.6» e a) :
    Triple («UC1_1.5/Q» e) a («UC1_18.6/Q» e) :=
  reduce_assignment h (fun t h => («UC1_18.6.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_18.7» (e : Env) (a : Occurrence) (h : «sem:UC1_18.7» e a) :
    Triple («UC1_18.6/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_18» (e : Env) (a : Occurrence) (h : «sem:UC1_18» e a) :
    Triple («UC1_2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC8_4.1» (e : Env) (a : Occurrence) (h : «sem:UC8_4.1» e a) :
    Triple («UC8_4.1/Q» e) a («UC8_4.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC8_4.2» (e : Env) (a : Occurrence) (h : «sem:UC8_4.2» e a) :
    Triple («UC8_4.1/Q» e) a («UC8_4.2/Q» e) :=
  reduce_assignment h (fun t h => («UC8_4.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC8_4.3» (e : Env) (a : Occurrence) (h : «sem:UC8_4.3» e a) :
    Triple («UC8_4.2/Q» e) a («UC8_4.2/Q» e) :=
  (reduce_send_event_port (M := («UC8_4.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC8_4.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC8_4.4» (e : Env) (a : Occurrence) (h : «sem:UC8_4.4» e a) :
    Triple («UC8_4.2/Q» e) a («UC8_4.2/Q» e) :=
  (reduce_send_event_port (M := («UC8_4.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC8_4.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC8_4.5» (e : Env) (a : Occurrence) (h : «sem:UC8_4.5» e a) :
    Triple («UC8_4.2/Q» e) a («UC8_4.5/Q» e) :=
  reduce_assignment h (fun t h => («UC8_4.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC8_4.6» (e : Env) (a : Occurrence) (h : «sem:UC8_4.6» e a) :
    Triple («UC8_4.5/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC8_4» (e : Env) (a : Occurrence) (h : «sem:UC8_4» e a) :
    Triple («UC8_4.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC8_5.1» (e : Env) (a : Occurrence) (h : «sem:UC8_5.1» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC8_5.2» (e : Env) (a : Occurrence) (h : «sem:UC8_5.2» e a) :
    Triple («UC1_2.1/Q» e) a («UC8_5.2/Q» e) :=
  reduce_assignment h (fun t h => («UC8_5.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC8_5.3» (e : Env) (a : Occurrence) (h : «sem:UC8_5.3» e a) :
    Triple («UC8_5.2/Q» e) a («UC8_5.2/Q» e) :=
  (reduce_send_event_port (M := («UC8_5.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC8_5.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC8_5.4» (e : Env) (a : Occurrence) (h : «sem:UC8_5.4» e a) :
    Triple («UC8_5.2/Q» e) a («UC8_5.2/Q» e) :=
  (reduce_send_event_port (M := («UC8_5.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC8_5.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC8_5.5» (e : Env) (a : Occurrence) (h : «sem:UC8_5.5» e a) :
    Triple («UC8_5.2/Q» e) a («UC8_5.5/Q» e) :=
  reduce_assignment h (fun t h => («UC8_5.5.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC8_5.6» (e : Env) (a : Occurrence) (h : «sem:UC8_5.6» e a) :
    Triple («UC8_5.5/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC8_5» (e : Env) (a : Occurrence) (h : «sem:UC8_5» e a) :
    Triple («UC1_2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_19.1» (e : Env) (a : Occurrence) (h : «sem:UC1_19.1» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_2.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_19.2» (e : Env) (a : Occurrence) (h : «sem:UC1_19.2» e a) :
    Triple («UC1_2.1/Q» e) a («UC1_19.2/Q» e) :=
  reduce_assignment h (fun t h => («UC1_19.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_19.3» (e : Env) (a : Occurrence) (h : «sem:UC1_19.3» e a) :
    Triple («UC1_19.2/Q» e) a («UC1_19.2/Q» e) :=
  (reduce_send_event_port (M := («UC1_19.2/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («UC1_19.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:UC1_19.4» (e : Env) (a : Occurrence) (h : «sem:UC1_19.4» e a) :
    Triple («UC1_19.2/Q» e) a («UC1_19.4/Q» e) :=
  reduce_assignment h (fun t h => («UC1_19.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_19.5» (e : Env) (a : Occurrence) (h : «sem:UC1_19.5» e a) :
    Triple («UC1_19.4/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_19» (e : Env) (a : Occurrence) (h : «sem:UC1_19» e a) :
    Triple («UC1_2.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_19a.1» (e : Env) (a : Occurrence) (h : «sem:UC1_19a.1» e a) :
    Triple («UC1_19a.1/Q» e) a («UC1_19a.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:UC1_19a.2» (e : Env) (a : Occurrence) (h : «sem:UC1_19a.2» e a) :
    Triple («UC1_19a.1/Q» e) a («UC1_19a.2/Q» e) :=
  reduce_assignment h (fun t h => («UC1_19a.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:UC1_19a.3» (e : Env) (a : Occurrence) (h : «sem:UC1_19a.3» e a) :
    Triple («UC1_19a.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:UC1_19a» (e : Env) (a : Occurrence) (h : «sem:UC1_19a» e a) :
    Triple («UC1_19a.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

/-! ### Reaching each send:  a performance of each node above it, its P true when it starts,
sends, with the port's guaranty true when the send starts -/

theorem «out:UC1_1.2@UC1_1.2» (e : Env) (a : Occurrence) (h : «sem:UC1_1.2» e a) (hP : («UC1_1.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_1.2@UC1_1» (e : Env) (a : Occurrence) (h : «sem:UC1_1» e a) (hP : (fun _ => True) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, hst, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_1.1» e a1 hs1 p1)
     exact «out:UC1_1.2@UC1_1.2» e a2 hs2 p2

theorem «out:UC1_1.4@UC1_1.4» (e : Env) (a : Occurrence) (h : «sem:UC1_1.4» e a) (hP : («UC1_1.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.sound_type (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_1.4@UC1_1» (e : Env) (a : Occurrence) (h : «sem:UC1_1» e a) (hP : (fun _ => True) (birth a)) :
    ∃ snd : Occurrence, Occurs e.sound_type (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, hst, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_1.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_1.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_1.3» e a3 hs3 p3)
     exact «out:UC1_1.4@UC1_1.4» e a4 hs4 p4

theorem «out:UC1_1.8@UC1_1.8» (e : Env) (a : Occurrence) (h : «sem:UC1_1.8» e a) (hP : («UC1_1.7/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_1.8@UC1_1» (e : Env) (a : Occurrence) (h : «sem:UC1_1» e a) (hP : (fun _ => True) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, hst, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_1.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_1.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_1.3» e a3 hs3 p3)
     have p5 := hc4 («tri:UC1_1.4» e a4 hs4 p4)
     have p6 := hc5 («tri:UC1_1.5» e a5 hs5 p5)
     have p7 := hc6 («tri:UC1_1.6» e a6 hs6 p6)
     have p8 := hc7 («tri:UC1_1.7» e a7 hs7 p7)
     exact «out:UC1_1.8@UC1_1.8» e a8 hs8 p8

theorem «out:EC4.3@EC4.3» (e : Env) (a : Occurrence) (h : «sem:EC4.3» e a) (hP : («EC4.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC4.3@EC4» (e : Env) (a : Occurrence) (h : «sem:EC4» e a) (hP : («EC4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC4.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC4.2» e a2 hs2 p2)
     exact «out:EC4.3@EC4.3» e a3 hs3 p3

theorem «out:EC4.5@EC4.5» (e : Env) (a : Occurrence) (h : «sem:EC4.5» e a) (hP : («EC4.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.sound_type (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC4.5@EC4» (e : Env) (a : Occurrence) (h : «sem:EC4» e a) (hP : («EC4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.sound_type (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC4.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC4.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC4.3» e a3 hs3 p3)
     have p5 := hc4 («tri:EC4.4» e a4 hs4 p4)
     exact «out:EC4.5@EC4.5» e a5 hs5 p5

theorem «out:EC4.7@EC4.7» (e : Env) (a : Occurrence) (h : «sem:EC4.7» e a) (hP : («EC4.6/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC4.7@EC4» (e : Env) (a : Occurrence) (h : «sem:EC4» e a) (hP : («EC4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC4.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC4.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC4.3» e a3 hs3 p3)
     have p5 := hc4 («tri:EC4.4» e a4 hs4 p4)
     have p6 := hc5 («tri:EC4.5» e a5 hs5 p5)
     have p7 := hc6 («tri:EC4.6» e a6 hs6 p6)
     exact «out:EC4.7@EC4.7» e a7 hs7 p7

theorem «out:EC4a.2@EC4a.2» (e : Env) (a : Occurrence) (h : «sem:EC4a.2» e a) (hP : («UC1_1.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.sound_type (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC4a.2@EC4a» (e : Env) (a : Occurrence) (h : «sem:EC4a» e a) (hP : («UC1_1.3/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.sound_type (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC4a.1» e a1 hs1 p1)
     exact «out:EC4a.2@EC4a.2» e a2 hs2 p2

theorem «out:EC4a.4@EC4a.4» (e : Env) (a : Occurrence) (h : «sem:EC4a.4» e a) (hP : («EC4a.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC4a.4@EC4a» (e : Env) (a : Occurrence) (h : «sem:EC4a» e a) (hP : («UC1_1.3/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC4a.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC4a.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC4a.3» e a3 hs3 p3)
     exact «out:EC4a.4@EC4a.4» e a4 hs4 p4

theorem «out:EC4b.3@EC4b.3» (e : Env) (a : Occurrence) (h : «sem:EC4b.3» e a) (hP : («EC4b.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC4b.3@EC4b» (e : Env) (a : Occurrence) (h : «sem:EC4b» e a) (hP : («EC4b.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC4b.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC4b.2» e a2 hs2 p2)
     exact «out:EC4b.3@EC4b.3» e a3 hs3 p3

theorem «out:EC4b.5@EC4b.5» (e : Env) (a : Occurrence) (h : «sem:EC4b.5» e a) (hP : («EC4.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.sound_type (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC4b.5@EC4b» (e : Env) (a : Occurrence) (h : «sem:EC4b» e a) (hP : («EC4b.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.sound_type (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC4b.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC4b.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC4b.3» e a3 hs3 p3)
     have p5 := hc4 («tri:EC4b.4» e a4 hs4 p4)
     exact «out:EC4b.5@EC4b.5» e a5 hs5 p5

theorem «out:EC4b.7@EC4b.7» (e : Env) (a : Occurrence) (h : «sem:EC4b.7» e a) (hP : («EC4b.6/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC4b.7@EC4b» (e : Env) (a : Occurrence) (h : «sem:EC4b» e a) (hP : («EC4b.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC4b.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC4b.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC4b.3» e a3 hs3 p3)
     have p5 := hc4 («tri:EC4b.4» e a4 hs4 p4)
     have p6 := hc5 («tri:EC4b.5» e a5 hs5 p5)
     have p7 := hc6 («tri:EC4b.6» e a6 hs6 p6)
     exact «out:EC4b.7@EC4b.7» e a7 hs7 p7

theorem «out:UC1_2.3@UC1_2.3» (e : Env) (a : Occurrence) (h : «sem:UC1_2.3» e a) (hP : («UC1_2.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_2.3@UC1_2» (e : Env) (a : Occurrence) (h : «sem:UC1_2» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_2.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_2.2» e a2 hs2 p2)
     exact «out:UC1_2.3@UC1_2.3» e a3 hs3 p3

theorem «out:EC17.2@EC17.2» (e : Env) (a : Occurrence) (h : «sem:EC17.2» e a) (hP : («EC17.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC17.2@EC17» (e : Env) (a : Occurrence) (h : «sem:EC17» e a) (hP : («EC17.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC17.1» e a1 hs1 p1)
     exact «out:EC17.2@EC17.2» e a2 hs2 p2

theorem «out:EC17.4@EC17.4» (e : Env) (a : Occurrence) (h : «sem:EC17.4» e a) (hP : («UC1_1.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.sound_type (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC17.4@EC17» (e : Env) (a : Occurrence) (h : «sem:EC17» e a) (hP : («EC17.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.sound_type (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC17.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC17.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC17.3» e a3 hs3 p3)
     exact «out:EC17.4@EC17.4» e a4 hs4 p4

theorem «out:EC17.6@EC17.6» (e : Env) (a : Occurrence) (h : «sem:EC17.6» e a) (hP : («EC17.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC17.6@EC17» (e : Env) (a : Occurrence) (h : «sem:EC17» e a) (hP : («EC17.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC17.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC17.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC17.3» e a3 hs3 p3)
     have p5 := hc4 («tri:EC17.4» e a4 hs4 p4)
     have p6 := hc5 («tri:EC17.5» e a5 hs5 p5)
     exact «out:EC17.6@EC17.6» e a6 hs6 p6

theorem «out:EC17a_stop_button_pressed.3@EC17a_stop_button_pressed.3» (e : Env) (a : Occurrence) (h : «sem:EC17a_stop_button_pressed.3» e a) (hP : («EC17a_stop_button_pressed.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC17a_stop_button_pressed.3@EC17a_stop_button_pressed» (e : Env) (a : Occurrence) (h : «sem:EC17a_stop_button_pressed» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC17a_stop_button_pressed.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC17a_stop_button_pressed.2» e a2 hs2 p2)
     exact «out:EC17a_stop_button_pressed.3@EC17a_stop_button_pressed.3» e a3 hs3 p3

theorem «out:EC17a_timeout.2@EC17a_timeout.2» (e : Env) (a : Occurrence) (h : «sem:EC17a_timeout.2» e a) (hP : («EC4a.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC17a_timeout.2@EC17a_timeout» (e : Env) (a : Occurrence) (h : «sem:EC17a_timeout» e a) (hP : («EC4a.3/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC17a_timeout.1» e a1 hs1 p1)
     exact «out:EC17a_timeout.2@EC17a_timeout.2» e a2 hs2 p2

theorem «out:UC1_3.2@UC1_3.2» (e : Env) (a : Occurrence) (h : «sem:UC1_3.2» e a) (hP : («UC1_3.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_3.2@UC1_3» (e : Env) (a : Occurrence) (h : «sem:UC1_3» e a) (hP : (fun _ => True) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_3.1» e a1 hs1 p1)
     exact «out:UC1_3.2@UC1_3.2» e a2 hs2 p2

theorem «out:UC1_3.3@UC1_3.3» (e : Env) (a : Occurrence) (h : «sem:UC1_3.3» e a) (hP : («UC1_3.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_3.3@UC1_3» (e : Env) (a : Occurrence) (h : «sem:UC1_3» e a) (hP : (fun _ => True) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_3.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_3.2» e a2 hs2 p2)
     exact «out:UC1_3.3@UC1_3.3» e a3 hs3 p3

theorem «out:UC1_3a.2@UC1_3a.2» (e : Env) (a : Occurrence) (h : «sem:UC1_3a.2» e a) (hP : («UC1_3a.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.authenticate_clinician (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_3a.2@UC1_3a» (e : Env) (a : Occurrence) (h : «sem:UC1_3a» e a) (hP : («UC1_3a.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.authenticate_clinician (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_3a.1» e a1 hs1 p1)
     exact «out:UC1_3a.2@UC1_3a.2» e a2 hs2 p2

theorem «out:UC1_3a.4@UC1_3a.4» (e : Env) (a : Occurrence) (h : «sem:UC1_3a.4» e a) (hP : («UC1_3a.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_3a.4@UC1_3a» (e : Env) (a : Occurrence) (h : «sem:UC1_3a» e a) (hP : («UC1_3a.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_3a.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_3a.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_3a.3» e a3 hs3 p3)
     exact «out:UC1_3a.4@UC1_3a.4» e a4 hs4 p4

theorem «out:UC1_3_rescan.2@UC1_3_rescan.2» (e : Env) (a : Occurrence) (h : «sem:UC1_3_rescan.2» e a) (hP : («UC1_3_rescan.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_3_rescan.2@UC1_3_rescan» (e : Env) (a : Occurrence) (h : «sem:UC1_3_rescan» e a) (hP : («UC1_3_rescan.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_3_rescan.1» e a1 hs1 p1)
     exact «out:UC1_3_rescan.2@UC1_3_rescan.2» e a2 hs2 p2

theorem «out:UC1_3_rescan.3@UC1_3_rescan.3» (e : Env) (a : Occurrence) (h : «sem:UC1_3_rescan.3» e a) (hP : («UC1_3_rescan.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_3_rescan.3@UC1_3_rescan» (e : Env) (a : Occurrence) (h : «sem:UC1_3_rescan» e a) (hP : («UC1_3_rescan.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_3_rescan.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_3_rescan.2» e a2 hs2 p2)
     exact «out:UC1_3_rescan.3@UC1_3_rescan.3» e a3 hs3 p3

theorem «out:UC1_4.3@UC1_4.3» (e : Env) (a : Occurrence) (h : «sem:UC1_4.3» e a) (hP : («UC1_4.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_4.3@UC1_4» (e : Env) (a : Occurrence) (h : «sem:UC1_4» e a) (hP : («UC1_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_4.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_4.2» e a2 hs2 p2)
     exact «out:UC1_4.3@UC1_4.3» e a3 hs3 p3

theorem «out:UC1_4.4@UC1_4.4» (e : Env) (a : Occurrence) (h : «sem:UC1_4.4» e a) (hP : («UC1_4.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_4.4@UC1_4» (e : Env) (a : Occurrence) (h : «sem:UC1_4» e a) (hP : («UC1_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_4.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_4.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_4.3» e a3 hs3 p3)
     exact «out:UC1_4.4@UC1_4.4» e a4 hs4 p4

theorem «out:UC1_4.6@UC1_4.6» (e : Env) (a : Occurrence) (h : «sem:UC1_4.6» e a) (hP : («UC1_4.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_4.6@UC1_4» (e : Env) (a : Occurrence) (h : «sem:UC1_4» e a) (hP : («UC1_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_4.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_4.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_4.3» e a3 hs3 p3)
     have p5 := hc4 («tri:UC1_4.4» e a4 hs4 p4)
     have p6 := hc5 («tri:UC1_4.5» e a5 hs5 p5)
     exact «out:UC1_4.6@UC1_4.6» e a6 hs6 p6

theorem «out:EC14.3@EC14.3» (e : Env) (a : Occurrence) (h : «sem:EC14.3» e a) (hP : («EC14.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC14.3@EC14» (e : Env) (a : Occurrence) (h : «sem:EC14» e a) (hP : («EC14.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC14.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC14.2» e a2 hs2 p2)
     exact «out:EC14.3@EC14.3» e a3 hs3 p3

theorem «out:EC14.5@EC14.5» (e : Env) (a : Occurrence) (h : «sem:EC14.5» e a) (hP : («EC14.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC14.5@EC14» (e : Env) (a : Occurrence) (h : «sem:EC14» e a) (hP : («EC14.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC14.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC14.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC14.3» e a3 hs3 p3)
     have p5 := hc4 («tri:EC14.4» e a4 hs4 p4)
     exact «out:EC14.5@EC14.5» e a5 hs5 p5

theorem «out:EC14a_stop_button_pressed.3@EC14a_stop_button_pressed.3» (e : Env) (a : Occurrence) (h : «sem:EC14a_stop_button_pressed.3» e a) (hP : («EC17a_stop_button_pressed.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC14a_stop_button_pressed.3@EC14a_stop_button_pressed» (e : Env) (a : Occurrence) (h : «sem:EC14a_stop_button_pressed» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC14a_stop_button_pressed.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC14a_stop_button_pressed.2» e a2 hs2 p2)
     exact «out:EC14a_stop_button_pressed.3@EC14a_stop_button_pressed.3» e a3 hs3 p3

theorem «out:EC14a_timeout.2@EC14a_timeout.2» (e : Env) (a : Occurrence) (h : «sem:EC14a_timeout.2» e a) (hP : («EC4a.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC14a_timeout.2@EC14a_timeout» (e : Env) (a : Occurrence) (h : «sem:EC14a_timeout» e a) (hP : («EC4a.3/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC14a_timeout.1» e a1 hs1 p1)
     exact «out:EC14a_timeout.2@EC14a_timeout.2» e a2 hs2 p2

theorem «out:UC1_5.2@UC1_5.2» (e : Env) (a : Occurrence) (h : «sem:UC1_5.2» e a) (hP : («UC1_3a.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.authenticate_patient (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_5.2@UC1_5» (e : Env) (a : Occurrence) (h : «sem:UC1_5» e a) (hP : («UC1_3a.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.authenticate_patient (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_5.1» e a1 hs1 p1)
     exact «out:UC1_5.2@UC1_5.2» e a2 hs2 p2

theorem «out:UC1_5.4@UC1_5.4» (e : Env) (a : Occurrence) (h : «sem:UC1_5.4» e a) (hP : («UC1_5.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_5.4@UC1_5» (e : Env) (a : Occurrence) (h : «sem:UC1_5» e a) (hP : («UC1_3a.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_5.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_5.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_5.3» e a3 hs3 p3)
     exact «out:UC1_5.4@UC1_5.4» e a4 hs4 p4

theorem «out:UC1_6.3@UC1_6.3» (e : Env) (a : Occurrence) (h : «sem:UC1_6.3» e a) (hP : («UC1_6.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_6.3@UC1_6» (e : Env) (a : Occurrence) (h : «sem:UC1_6» e a) (hP : («UC1_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_6.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_6.2» e a2 hs2 p2)
     exact «out:UC1_6.3@UC1_6.3» e a3 hs3 p3

theorem «out:UC1_6.4@UC1_6.4» (e : Env) (a : Occurrence) (h : «sem:UC1_6.4» e a) (hP : («UC1_6.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_6.4@UC1_6» (e : Env) (a : Occurrence) (h : «sem:UC1_6» e a) (hP : («UC1_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_6.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_6.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_6.3» e a3 hs3 p3)
     exact «out:UC1_6.4@UC1_6.4» e a4 hs4 p4

theorem «out:UC1_6.6@UC1_6.6» (e : Env) (a : Occurrence) (h : «sem:UC1_6.6» e a) (hP : («UC1_6.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_6.6@UC1_6» (e : Env) (a : Occurrence) (h : «sem:UC1_6» e a) (hP : («UC1_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_6.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_6.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_6.3» e a3 hs3 p3)
     have p5 := hc4 («tri:UC1_6.4» e a4 hs4 p4)
     have p6 := hc5 («tri:UC1_6.5» e a5 hs5 p5)
     exact «out:UC1_6.6@UC1_6.6» e a6 hs6 p6

theorem «out:EC15.3@EC15.3» (e : Env) (a : Occurrence) (h : «sem:EC15.3» e a) (hP : («EC15.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC15.3@EC15» (e : Env) (a : Occurrence) (h : «sem:EC15» e a) (hP : («EC14.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC15.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC15.2» e a2 hs2 p2)
     exact «out:EC15.3@EC15.3» e a3 hs3 p3

theorem «out:EC15.5@EC15.5» (e : Env) (a : Occurrence) (h : «sem:EC15.5» e a) (hP : («EC15.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC15.5@EC15» (e : Env) (a : Occurrence) (h : «sem:EC15» e a) (hP : («EC14.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC15.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC15.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC15.3» e a3 hs3 p3)
     have p5 := hc4 («tri:EC15.4» e a4 hs4 p4)
     exact «out:EC15.5@EC15.5» e a5 hs5 p5

theorem «out:EC15a_stop_button_pressed.3@EC15a_stop_button_pressed.3» (e : Env) (a : Occurrence) (h : «sem:EC15a_stop_button_pressed.3» e a) (hP : («EC17a_stop_button_pressed.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC15a_stop_button_pressed.3@EC15a_stop_button_pressed» (e : Env) (a : Occurrence) (h : «sem:EC15a_stop_button_pressed» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC15a_stop_button_pressed.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC15a_stop_button_pressed.2» e a2 hs2 p2)
     exact «out:EC15a_stop_button_pressed.3@EC15a_stop_button_pressed.3» e a3 hs3 p3

theorem «out:EC15a_timeout.2@EC15a_timeout.2» (e : Env) (a : Occurrence) (h : «sem:EC15a_timeout.2» e a) (hP : («EC4a.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC15a_timeout.2@EC15a_timeout» (e : Env) (a : Occurrence) (h : «sem:EC15a_timeout» e a) (hP : («EC4a.3/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC15a_timeout.1» e a1 hs1 p1)
     exact «out:EC15a_timeout.2@EC15a_timeout.2» e a2 hs2 p2

theorem «out:UC1_7.2@UC1_7.2» (e : Env) (a : Occurrence) (h : «sem:UC1_7.2» e a) (hP : («UC1_3a.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.authenticate_prescription (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_7.2@UC1_7» (e : Env) (a : Occurrence) (h : «sem:UC1_7» e a) (hP : («UC1_3a.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.authenticate_prescription (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_7.1» e a1 hs1 p1)
     exact «out:UC1_7.2@UC1_7.2» e a2 hs2 p2

theorem «out:UC1_7.4@UC1_7.4» (e : Env) (a : Occurrence) (h : «sem:UC1_7.4» e a) (hP : («UC1_7.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_7.4@UC1_7» (e : Env) (a : Occurrence) (h : «sem:UC1_7» e a) (hP : («UC1_3a.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_7.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_7.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_7.3» e a3 hs3 p3)
     exact «out:UC1_7.4@UC1_7.4» e a4 hs4 p4

theorem «out:UC1_8.2@UC1_8.2» (e : Env) (a : Occurrence) (h : «sem:UC1_8.2» e a) (hP : («UC1_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.check_prescription (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_8.2@UC1_8» (e : Env) (a : Occurrence) (h : «sem:UC1_8» e a) (hP : («UC1_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.check_prescription (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_8.1» e a1 hs1 p1)
     exact «out:UC1_8.2@UC1_8.2» e a2 hs2 p2

theorem «out:UC1_8.4@UC1_8.4» (e : Env) (a : Occurrence) (h : «sem:UC1_8.4» e a) (hP : («UC1_8.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_8.4@UC1_8» (e : Env) (a : Occurrence) (h : «sem:UC1_8» e a) (hP : («UC1_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_8.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_8.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_8.3» e a3 hs3 p3)
     exact «out:UC1_8.4@UC1_8.4» e a4 hs4 p4

theorem «out:EC16.3@EC16.3» (e : Env) (a : Occurrence) (h : «sem:EC16.3» e a) (hP : («EC16.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC16.3@EC16» (e : Env) (a : Occurrence) (h : «sem:EC16» e a) (hP : («EC14.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC16.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC16.2» e a2 hs2 p2)
     exact «out:EC16.3@EC16.3» e a3 hs3 p3

theorem «out:EC16.5@EC16.5» (e : Env) (a : Occurrence) (h : «sem:EC16.5» e a) (hP : («EC16.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC16.5@EC16» (e : Env) (a : Occurrence) (h : «sem:EC16» e a) (hP : («EC14.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC16.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC16.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC16.3» e a3 hs3 p3)
     have p5 := hc4 («tri:EC16.4» e a4 hs4 p4)
     exact «out:EC16.5@EC16.5» e a5 hs5 p5

theorem «out:EC16a_stop_button_pressed.3@EC16a_stop_button_pressed.3» (e : Env) (a : Occurrence) (h : «sem:EC16a_stop_button_pressed.3» e a) (hP : («EC17a_stop_button_pressed.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC16a_stop_button_pressed.3@EC16a_stop_button_pressed» (e : Env) (a : Occurrence) (h : «sem:EC16a_stop_button_pressed» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC16a_stop_button_pressed.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC16a_stop_button_pressed.2» e a2 hs2 p2)
     exact «out:EC16a_stop_button_pressed.3@EC16a_stop_button_pressed.3» e a3 hs3 p3

theorem «out:EC16a_timeout.2@EC16a_timeout.2» (e : Env) (a : Occurrence) (h : «sem:EC16a_timeout.2» e a) (hP : («EC4a.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC16a_timeout.2@EC16a_timeout» (e : Env) (a : Occurrence) (h : «sem:EC16a_timeout» e a) (hP : («EC4a.3/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC16a_timeout.1» e a1 hs1 p1)
     exact «out:EC16a_timeout.2@EC16a_timeout.2» e a2 hs2 p2

theorem «out:UC1_9a.3@UC1_9a.3» (e : Env) (a : Occurrence) (h : «sem:UC1_9a.3» e a) (hP : («UC1_9a.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_9a.3@UC1_9a» (e : Env) (a : Occurrence) (h : «sem:UC1_9a» e a) (hP : («UC1_9a.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_9a.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_9a.2» e a2 hs2 p2)
     exact «out:UC1_9a.3@UC1_9a.3» e a3 hs3 p3

theorem «out:UC1_9a.5@UC1_9a.5» (e : Env) (a : Occurrence) (h : «sem:UC1_9a.5» e a) (hP : («UC1_9a.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_9a.5@UC1_9a» (e : Env) (a : Occurrence) (h : «sem:UC1_9a» e a) (hP : («UC1_9a.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_9a.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_9a.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_9a.3» e a3 hs3 p3)
     have p5 := hc4 («tri:UC1_9a.4» e a4 hs4 p4)
     exact «out:UC1_9a.5@UC1_9a.5» e a5 hs5 p5

theorem «out:UC1_9b_stop_button_pressed.3@UC1_9b_stop_button_pressed.3» (e : Env) (a : Occurrence) (h : «sem:UC1_9b_stop_button_pressed.3» e a) (hP : («EC17a_stop_button_pressed.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_9b_stop_button_pressed.3@UC1_9b_stop_button_pressed» (e : Env) (a : Occurrence) (h : «sem:UC1_9b_stop_button_pressed» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_9b_stop_button_pressed.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_9b_stop_button_pressed.2» e a2 hs2 p2)
     exact «out:UC1_9b_stop_button_pressed.3@UC1_9b_stop_button_pressed.3» e a3 hs3 p3

theorem «out:UC1_9b_timeout.2@UC1_9b_timeout.2» (e : Env) (a : Occurrence) (h : «sem:UC1_9b_timeout.2» e a) (hP : («EC4a.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_9b_timeout.2@UC1_9b_timeout» (e : Env) (a : Occurrence) (h : «sem:UC1_9b_timeout» e a) (hP : («EC4a.3/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_9b_timeout.1» e a1 hs1 p1)
     exact «out:UC1_9b_timeout.2@UC1_9b_timeout.2» e a2 hs2 p2

theorem «out:EC3.3@EC3.3» (e : Env) (a : Occurrence) (h : «sem:EC3.3» e a) (hP : («EC3.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC3.3@EC3» (e : Env) (a : Occurrence) (h : «sem:EC3» e a) (hP : («EC3.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC3.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC3.2» e a2 hs2 p2)
     exact «out:EC3.3@EC3.3» e a3 hs3 p3

theorem «out:EC3.5@EC3.5» (e : Env) (a : Occurrence) (h : «sem:EC3.5» e a) (hP : («EC3.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC3.5@EC3» (e : Env) (a : Occurrence) (h : «sem:EC3» e a) (hP : («EC3.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC3.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC3.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC3.3» e a3 hs3 p3)
     have p5 := hc4 («tri:EC3.4» e a4 hs4 p4)
     exact «out:EC3.5@EC3.5» e a5 hs5 p5

theorem «out:EC3a_stop_button_pressed.3@EC3a_stop_button_pressed.3» (e : Env) (a : Occurrence) (h : «sem:EC3a_stop_button_pressed.3» e a) (hP : («EC17a_stop_button_pressed.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC3a_stop_button_pressed.3@EC3a_stop_button_pressed» (e : Env) (a : Occurrence) (h : «sem:EC3a_stop_button_pressed» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC3a_stop_button_pressed.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC3a_stop_button_pressed.2» e a2 hs2 p2)
     exact «out:EC3a_stop_button_pressed.3@EC3a_stop_button_pressed.3» e a3 hs3 p3

theorem «out:EC3a_timeout.2@EC3a_timeout.2» (e : Env) (a : Occurrence) (h : «sem:EC3a_timeout.2» e a) (hP : («EC4a.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC3a_timeout.2@EC3a_timeout» (e : Env) (a : Occurrence) (h : «sem:EC3a_timeout» e a) (hP : («EC4a.3/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC3a_timeout.1» e a1 hs1 p1)
     exact «out:EC3a_timeout.2@EC3a_timeout.2» e a2 hs2 p2

theorem «out:EC2.3@EC2.3» (e : Env) (a : Occurrence) (h : «sem:EC2.3» e a) (hP : («EC2.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC2.3@EC2» (e : Env) (a : Occurrence) (h : «sem:EC2» e a) (hP : («EC2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC2.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC2.2» e a2 hs2 p2)
     exact «out:EC2.3@EC2.3» e a3 hs3 p3

theorem «out:EC2.5@EC2.5» (e : Env) (a : Occurrence) (h : «sem:EC2.5» e a) (hP : («EC2.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC2.5@EC2» (e : Env) (a : Occurrence) (h : «sem:EC2» e a) (hP : («EC2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC2.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC2.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC2.3» e a3 hs3 p3)
     have p5 := hc4 («tri:EC2.4» e a4 hs4 p4)
     exact «out:EC2.5@EC2.5» e a5 hs5 p5

theorem «out:EC2a_stop_button_pressed.3@EC2a_stop_button_pressed.3» (e : Env) (a : Occurrence) (h : «sem:EC2a_stop_button_pressed.3» e a) (hP : («EC17a_stop_button_pressed.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC2a_stop_button_pressed.3@EC2a_stop_button_pressed» (e : Env) (a : Occurrence) (h : «sem:EC2a_stop_button_pressed» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC2a_stop_button_pressed.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC2a_stop_button_pressed.2» e a2 hs2 p2)
     exact «out:EC2a_stop_button_pressed.3@EC2a_stop_button_pressed.3» e a3 hs3 p3

theorem «out:EC2a_timeout.2@EC2a_timeout.2» (e : Env) (a : Occurrence) (h : «sem:EC2a_timeout.2» e a) (hP : («EC4a.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC2a_timeout.2@EC2a_timeout» (e : Env) (a : Occurrence) (h : «sem:EC2a_timeout» e a) (hP : («EC4a.3/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC2a_timeout.1» e a1 hs1 p1)
     exact «out:EC2a_timeout.2@EC2a_timeout.2» e a2 hs2 p2

theorem «out:UC1_9c.3@UC1_9c.3» (e : Env) (a : Occurrence) (h : «sem:UC1_9c.3» e a) (hP : («UC1_9c.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_9c.3@UC1_9c» (e : Env) (a : Occurrence) (h : «sem:UC1_9c» e a) (hP : («UC1_9c.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_9c.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_9c.2» e a2 hs2 p2)
     exact «out:UC1_9c.3@UC1_9c.3» e a3 hs3 p3

theorem «out:UC1_9c.4@UC1_9c.4» (e : Env) (a : Occurrence) (h : «sem:UC1_9c.4» e a) (hP : («UC1_9c.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.begin_infusion (effectiveEnd snd) ∧ (M_UC1_10_display_insert_vial e) (birth snd) :=
  ⟨a, h.2, («UC1_9c.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:UC1_9c.4@UC1_9c» (e : Env) (a : Occurrence) (h : «sem:UC1_9c» e a) (hP : («UC1_9c.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.begin_infusion (effectiveEnd snd) ∧ (M_UC1_10_display_insert_vial e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_9c.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_9c.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_9c.3» e a3 hs3 p3)
     exact «out:UC1_9c.4@UC1_9c.4» e a4 hs4 p4

theorem «out:UC1_9c.6@UC1_9c.6» (e : Env) (a : Occurrence) (h : «sem:UC1_9c.6» e a) (hP : («UC1_9c.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_9c.6@UC1_9c» (e : Env) (a : Occurrence) (h : «sem:UC1_9c» e a) (hP : («UC1_9c.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_9c.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_9c.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_9c.3» e a3 hs3 p3)
     have p5 := hc4 («tri:UC1_9c.4» e a4 hs4 p4)
     have p6 := hc5 («tri:UC1_9c.5» e a5 hs5 p5)
     exact «out:UC1_9c.6@UC1_9c.6» e a6 hs6 p6

theorem «out:UC1_10.3@UC1_10.3» (e : Env) (a : Occurrence) (h : «sem:UC1_10.3» e a) (hP : («UC1_10.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_10.3@UC1_10» (e : Env) (a : Occurrence) (h : «sem:UC1_10» e a) (hP : («UC1_10.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_10.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_10.2» e a2 hs2 p2)
     exact «out:UC1_10.3@UC1_10.3» e a3 hs3 p3

theorem «out:UC1_10.7@UC1_10.7» (e : Env) (a : Occurrence) (h : «sem:UC1_10.7» e a) (hP : («UC1_10.6/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_10.7@UC1_10» (e : Env) (a : Occurrence) (h : «sem:UC1_10» e a) (hP : («UC1_10.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_10.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_10.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_10.3» e a3 hs3 p3)
     have p5 := hc4 («tri:UC1_10.4» e a4 hs4 p4)
     have p6 := hc5 («tri:UC1_10.5» e a5 hs5 p5)
     have p7 := hc6 («tri:UC1_10.6» e a6 hs6 p6)
     exact «out:UC1_10.7@UC1_10.7» e a7 hs7 p7

theorem «out:UC1_11.2@UC1_11.2» (e : Env) (a : Occurrence) (h : «sem:UC1_11.2» e a) (hP : («UC1_11.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_11.2@UC1_11» (e : Env) (a : Occurrence) (h : «sem:UC1_11» e a) (hP : («UC1_11.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_11.1» e a1 hs1 p1)
     exact «out:UC1_11.2@UC1_11.2» e a2 hs2 p2

theorem «out:UC1_11.4@UC1_11.4» (e : Env) (a : Occurrence) (h : «sem:UC1_11.4» e a) (hP : («UC1_11.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_11.4@UC1_11» (e : Env) (a : Occurrence) (h : «sem:UC1_11» e a) (hP : («UC1_11.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_11.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_11.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_11.3» e a3 hs3 p3)
     exact «out:UC1_11.4@UC1_11.4» e a4 hs4 p4

theorem «out:UC1_12.3@UC1_12.3» (e : Env) (a : Occurrence) (h : «sem:UC1_12.3» e a) (hP : («UC1_12.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_12.3@UC1_12» (e : Env) (a : Occurrence) (h : «sem:UC1_12» e a) (hP : («UC1_12.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_12.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_12.2» e a2 hs2 p2)
     exact «out:UC1_12.3@UC1_12.3» e a3 hs3 p3

theorem «out:UC1_12.4@UC1_12.4» (e : Env) (a : Occurrence) (h : «sem:UC1_12.4» e a) (hP : («UC1_12.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.begin_priming (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_12.4@UC1_12» (e : Env) (a : Occurrence) (h : «sem:UC1_12» e a) (hP : («UC1_12.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.begin_priming (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_12.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_12.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_12.3» e a3 hs3 p3)
     exact «out:UC1_12.4@UC1_12.4» e a4 hs4 p4

theorem «out:UC1_12.6@UC1_12.6» (e : Env) (a : Occurrence) (h : «sem:UC1_12.6» e a) (hP : («UC1_12.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_12.6@UC1_12» (e : Env) (a : Occurrence) (h : «sem:UC1_12» e a) (hP : («UC1_12.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_12.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_12.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_12.3» e a3 hs3 p3)
     have p5 := hc4 («tri:UC1_12.4» e a4 hs4 p4)
     have p6 := hc5 («tri:UC1_12.5» e a5 hs5 p5)
     exact «out:UC1_12.6@UC1_12.6» e a6 hs6 p6

theorem «out:UC1_13.3@UC1_13.3» (e : Env) (a : Occurrence) (h : «sem:UC1_13.3» e a) (hP : («UC1_13.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_13.3@UC1_13» (e : Env) (a : Occurrence) (h : «sem:UC1_13» e a) (hP : («UC1_13.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_13.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_13.2» e a2 hs2 p2)
     exact «out:UC1_13.3@UC1_13.3» e a3 hs3 p3

theorem «out:UC1_13.4@UC1_13.4» (e : Env) (a : Occurrence) (h : «sem:UC1_13.4» e a) (hP : («UC1_13.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.end_priming (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_13.4@UC1_13» (e : Env) (a : Occurrence) (h : «sem:UC1_13» e a) (hP : («UC1_13.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.end_priming (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_13.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_13.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_13.3» e a3 hs3 p3)
     exact «out:UC1_13.4@UC1_13.4» e a4 hs4 p4

theorem «out:UC1_13.6@UC1_13.6» (e : Env) (a : Occurrence) (h : «sem:UC1_13.6» e a) (hP : («UC1_13.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_13.6@UC1_13» (e : Env) (a : Occurrence) (h : «sem:UC1_13» e a) (hP : («UC1_13.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_13.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_13.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_13.3» e a3 hs3 p3)
     have p5 := hc4 («tri:UC1_13.4» e a4 hs4 p4)
     have p6 := hc5 («tri:UC1_13.5» e a5 hs5 p5)
     exact «out:UC1_13.6@UC1_13.6» e a6 hs6 p6

theorem «out:EC6.2@EC6.2» (e : Env) (a : Occurrence) (h : «sem:EC6.2» e a) (hP : («EC6.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC6.2@EC6» (e : Env) (a : Occurrence) (h : «sem:EC6» e a) (hP : («EC6.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC6.1» e a1 hs1 p1)
     exact «out:EC6.2@EC6.2» e a2 hs2 p2

theorem «out:EC6.3@EC6.3» (e : Env) (a : Occurrence) (h : «sem:EC6.3» e a) (hP : («EC6.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.end_priming (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC6.3@EC6» (e : Env) (a : Occurrence) (h : «sem:EC6» e a) (hP : («EC6.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.end_priming (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC6.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC6.2» e a2 hs2 p2)
     exact «out:EC6.3@EC6.3» e a3 hs3 p3

theorem «out:EC6.4@EC6.4» (e : Env) (a : Occurrence) (h : «sem:EC6.4» e a) (hP : («EC6.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.priming_failure (effectiveEnd snd) ∧ («priming_failure/M» e) (birth snd) :=
  ⟨a, h.2, («EC6.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:EC6.4@EC6» (e : Env) (a : Occurrence) (h : «sem:EC6» e a) (hP : («EC6.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.priming_failure (effectiveEnd snd) ∧ («priming_failure/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC6.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC6.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC6.3» e a3 hs3 p3)
     exact «out:EC6.4@EC6.4» e a4 hs4 p4

theorem «out:EC6.6@EC6.6» (e : Env) (a : Occurrence) (h : «sem:EC6.6» e a) (hP : («EC6.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC6.6@EC6» (e : Env) (a : Occurrence) (h : «sem:EC6» e a) (hP : («EC6.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC6.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC6.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC6.3» e a3 hs3 p3)
     have p5 := hc4 («tri:EC6.4» e a4 hs4 p4)
     have p6 := hc5 («tri:EC6.5» e a5 hs5 p5)
     exact «out:EC6.6@EC6.6» e a6 hs6 p6

theorem «out:EC6a_stop_button_pressed.3@EC6a_stop_button_pressed.3» (e : Env) (a : Occurrence) (h : «sem:EC6a_stop_button_pressed.3» e a) (hP : («EC17a_stop_button_pressed.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC6a_stop_button_pressed.3@EC6a_stop_button_pressed» (e : Env) (a : Occurrence) (h : «sem:EC6a_stop_button_pressed» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC6a_stop_button_pressed.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC6a_stop_button_pressed.2» e a2 hs2 p2)
     exact «out:EC6a_stop_button_pressed.3@EC6a_stop_button_pressed.3» e a3 hs3 p3

theorem «out:EC6a_timeout.2@EC6a_timeout.2» (e : Env) (a : Occurrence) (h : «sem:EC6a_timeout.2» e a) (hP : («EC4a.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC6a_timeout.2@EC6a_timeout» (e : Env) (a : Occurrence) (h : «sem:EC6a_timeout» e a) (hP : («EC4a.3/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC6a_timeout.1» e a1 hs1 p1)
     exact «out:EC6a_timeout.2@EC6a_timeout.2» e a2 hs2 p2

theorem «out:UC1_15.2@UC1_15.2» (e : Env) (a : Occurrence) (h : «sem:UC1_15.2» e a) (hP : («UC1_12.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.begin_infusion (effectiveEnd snd) ∧ (M_UC1_10_display_insert_vial e) (birth snd) :=
  ⟨a, h.2, («UC1_15.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:UC1_15.2@UC1_15» (e : Env) (a : Occurrence) (h : «sem:UC1_15» e a) (hP : («UC1_12.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.begin_infusion (effectiveEnd snd) ∧ (M_UC1_10_display_insert_vial e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_15.1» e a1 hs1 p1)
     exact «out:UC1_15.2@UC1_15.2» e a2 hs2 p2

theorem «out:UC1_15.4@UC1_15.4» (e : Env) (a : Occurrence) (h : «sem:UC1_15.4» e a) (hP : («UC1_15.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_15.4@UC1_15» (e : Env) (a : Occurrence) (h : «sem:UC1_15» e a) (hP : («UC1_12.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_15.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_15.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_15.3» e a3 hs3 p3)
     exact «out:UC1_15.4@UC1_15.4» e a4 hs4 p4

theorem «out:EC24_wristband_pause.2@EC24_wristband_pause.2» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_pause.2» e a) (hP : («EC24_wristband_pause.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_wristband_pause.2@EC24_wristband_pause» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_pause» e a) (hP : («EC24_wristband_pause.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_wristband_pause.1» e a1 hs1 p1)
     exact «out:EC24_wristband_pause.2@EC24_wristband_pause.2» e a2 hs2 p2

theorem «out:EC24_wristband_pause.3@EC24_wristband_pause.3» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_pause.3» e a) (hP : («EC24_wristband_pause.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧ («long_pause/M» e) (birth snd) :=
  ⟨a, h.2, («EC24_wristband_pause.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:EC24_wristband_pause.3@EC24_wristband_pause» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_pause» e a) (hP : («EC24_wristband_pause.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧ («long_pause/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_wristband_pause.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_wristband_pause.2» e a2 hs2 p2)
     exact «out:EC24_wristband_pause.3@EC24_wristband_pause.3» e a3 hs3 p3

theorem «out:EC24_wristband_resume.3@EC24_wristband_resume.3» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_resume.3» e a) (hP : («UC1_4.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_wristband_resume.3@EC24_wristband_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_resume» e a) (hP : («UC1_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_wristband_resume.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_wristband_resume.2» e a2 hs2 p2)
     exact «out:EC24_wristband_resume.3@EC24_wristband_resume.3» e a3 hs3 p3

theorem «out:EC24_wristband_resume.4@EC24_wristband_resume.4» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_resume.4» e a) (hP : («UC1_4.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_wristband_resume.4@EC24_wristband_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_resume» e a) (hP : («UC1_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_wristband_resume.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_wristband_resume.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC24_wristband_resume.3» e a3 hs3 p3)
     exact «out:EC24_wristband_resume.4@EC24_wristband_resume.4» e a4 hs4 p4

theorem «out:EC24_wristband_resume.6@EC24_wristband_resume.6» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_resume.6» e a) (hP : («EC24_wristband_resume.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_wristband_resume.6@EC24_wristband_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_wristband_resume» e a) (hP : («UC1_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_wristband_resume.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_wristband_resume.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC24_wristband_resume.3» e a3 hs3 p3)
     have p5 := hc4 («tri:EC24_wristband_resume.4» e a4 hs4 p4)
     have p6 := hc5 («tri:EC24_wristband_resume.5» e a5 hs5 p5)
     exact «out:EC24_wristband_resume.6@EC24_wristband_resume.6» e a6 hs6 p6

theorem «out:EC24_label_pause.2@EC24_label_pause.2» (e : Env) (a : Occurrence) (h : «sem:EC24_label_pause.2» e a) (hP : («EC24_wristband_pause.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_label_pause.2@EC24_label_pause» (e : Env) (a : Occurrence) (h : «sem:EC24_label_pause» e a) (hP : («EC24_wristband_pause.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_label_pause.1» e a1 hs1 p1)
     exact «out:EC24_label_pause.2@EC24_label_pause.2» e a2 hs2 p2

theorem «out:EC24_label_pause.3@EC24_label_pause.3» (e : Env) (a : Occurrence) (h : «sem:EC24_label_pause.3» e a) (hP : («EC24_wristband_pause.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧ («long_pause/M» e) (birth snd) :=
  ⟨a, h.2, («EC24_label_pause.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:EC24_label_pause.3@EC24_label_pause» (e : Env) (a : Occurrence) (h : «sem:EC24_label_pause» e a) (hP : («EC24_wristband_pause.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧ («long_pause/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_label_pause.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_label_pause.2» e a2 hs2 p2)
     exact «out:EC24_label_pause.3@EC24_label_pause.3» e a3 hs3 p3

theorem «out:EC24_label_resume.3@EC24_label_resume.3» (e : Env) (a : Occurrence) (h : «sem:EC24_label_resume.3» e a) (hP : («UC1_6.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_label_resume.3@EC24_label_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_label_resume» e a) (hP : («UC1_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_label_resume.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_label_resume.2» e a2 hs2 p2)
     exact «out:EC24_label_resume.3@EC24_label_resume.3» e a3 hs3 p3

theorem «out:EC24_label_resume.4@EC24_label_resume.4» (e : Env) (a : Occurrence) (h : «sem:EC24_label_resume.4» e a) (hP : («UC1_6.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_label_resume.4@EC24_label_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_label_resume» e a) (hP : («UC1_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_label_resume.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_label_resume.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC24_label_resume.3» e a3 hs3 p3)
     exact «out:EC24_label_resume.4@EC24_label_resume.4» e a4 hs4 p4

theorem «out:EC24_label_resume.6@EC24_label_resume.6» (e : Env) (a : Occurrence) (h : «sem:EC24_label_resume.6» e a) (hP : («EC24_wristband_resume.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_label_resume.6@EC24_label_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_label_resume» e a) (hP : («UC1_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_label_resume.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_label_resume.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC24_label_resume.3» e a3 hs3 p3)
     have p5 := hc4 («tri:EC24_label_resume.4» e a4 hs4 p4)
     have p6 := hc5 («tri:EC24_label_resume.5» e a5 hs5 p5)
     exact «out:EC24_label_resume.6@EC24_label_resume.6» e a6 hs6 p6

theorem «out:EC24_check_pause.2@EC24_check_pause.2» (e : Env) (a : Occurrence) (h : «sem:EC24_check_pause.2» e a) (hP : («EC24_wristband_pause.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_check_pause.2@EC24_check_pause» (e : Env) (a : Occurrence) (h : «sem:EC24_check_pause» e a) (hP : («EC24_wristband_pause.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_check_pause.1» e a1 hs1 p1)
     exact «out:EC24_check_pause.2@EC24_check_pause.2» e a2 hs2 p2

theorem «out:EC24_check_pause.3@EC24_check_pause.3» (e : Env) (a : Occurrence) (h : «sem:EC24_check_pause.3» e a) (hP : («EC24_wristband_pause.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧ («long_pause/M» e) (birth snd) :=
  ⟨a, h.2, («EC24_check_pause.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:EC24_check_pause.3@EC24_check_pause» (e : Env) (a : Occurrence) (h : «sem:EC24_check_pause» e a) (hP : («EC24_wristband_pause.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧ («long_pause/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_check_pause.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_check_pause.2» e a2 hs2 p2)
     exact «out:EC24_check_pause.3@EC24_check_pause.3» e a3 hs3 p3

theorem «out:EC24_check_resume.2@EC24_check_resume.2» (e : Env) (a : Occurrence) (h : «sem:EC24_check_resume.2» e a) (hP : («UC1_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.check_prescription (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_check_resume.2@EC24_check_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_check_resume» e a) (hP : («UC1_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.check_prescription (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_check_resume.1» e a1 hs1 p1)
     exact «out:EC24_check_resume.2@EC24_check_resume.2» e a2 hs2 p2

theorem «out:EC24_check_resume.4@EC24_check_resume.4» (e : Env) (a : Occurrence) (h : «sem:EC24_check_resume.4» e a) (hP : («EC24_wristband_resume.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_check_resume.4@EC24_check_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_check_resume» e a) (hP : («UC1_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_check_resume.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_check_resume.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC24_check_resume.3» e a3 hs3 p3)
     exact «out:EC24_check_resume.4@EC24_check_resume.4» e a4 hs4 p4

theorem «out:EC24_vial_pause.2@EC24_vial_pause.2» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_pause.2» e a) (hP : («EC24_vial_pause.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_vial_pause.2@EC24_vial_pause» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_pause» e a) (hP : («EC24_vial_pause.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_vial_pause.1» e a1 hs1 p1)
     exact «out:EC24_vial_pause.2@EC24_vial_pause.2» e a2 hs2 p2

theorem «out:EC24_vial_pause.3@EC24_vial_pause.3» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_pause.3» e a) (hP : («EC24_vial_pause.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧ («long_pause/M» e) (birth snd) :=
  ⟨a, h.2, («EC24_vial_pause.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:EC24_vial_pause.3@EC24_vial_pause» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_pause» e a) (hP : («EC24_vial_pause.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧ («long_pause/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_vial_pause.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_vial_pause.2» e a2 hs2 p2)
     exact «out:EC24_vial_pause.3@EC24_vial_pause.3» e a3 hs3 p3

theorem «out:EC24_vial_resume.3@EC24_vial_resume.3» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_resume.3» e a) (hP : («UC1_9c.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_vial_resume.3@EC24_vial_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_resume» e a) (hP : («EC24_vial_resume.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_vial_resume.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_vial_resume.2» e a2 hs2 p2)
     exact «out:EC24_vial_resume.3@EC24_vial_resume.3» e a3 hs3 p3

theorem «out:EC24_vial_resume.5@EC24_vial_resume.5» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_resume.5» e a) (hP : («EC24_vial_resume.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_vial_resume.5@EC24_vial_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_vial_resume» e a) (hP : («EC24_vial_resume.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_vial_resume.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_vial_resume.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC24_vial_resume.3» e a3 hs3 p3)
     have p5 := hc4 («tri:EC24_vial_resume.4» e a4 hs4 p4)
     exact «out:EC24_vial_resume.5@EC24_vial_resume.5» e a5 hs5 p5

theorem «out:EC24_prime_pause.2@EC24_prime_pause.2» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_pause.2» e a) (hP : («EC24_vial_pause.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_prime_pause.2@EC24_prime_pause» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_pause» e a) (hP : («EC24_vial_pause.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_prime_pause.1» e a1 hs1 p1)
     exact «out:EC24_prime_pause.2@EC24_prime_pause.2» e a2 hs2 p2

theorem «out:EC24_prime_pause.3@EC24_prime_pause.3» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_pause.3» e a) (hP : («EC24_vial_pause.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧ («long_pause/M» e) (birth snd) :=
  ⟨a, h.2, («EC24_prime_pause.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:EC24_prime_pause.3@EC24_prime_pause» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_pause» e a) (hP : («EC24_vial_pause.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧ («long_pause/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_prime_pause.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_prime_pause.2» e a2 hs2 p2)
     exact «out:EC24_prime_pause.3@EC24_prime_pause.3» e a3 hs3 p3

theorem «out:EC24_prime_resume.3@EC24_prime_resume.3» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_resume.3» e a) (hP : («UC1_11.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_prime_resume.3@EC24_prime_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_resume» e a) (hP : («EC24_vial_resume.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_prime_resume.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_prime_resume.2» e a2 hs2 p2)
     exact «out:EC24_prime_resume.3@EC24_prime_resume.3» e a3 hs3 p3

theorem «out:EC24_prime_resume.5@EC24_prime_resume.5» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_resume.5» e a) (hP : («EC24_vial_resume.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_prime_resume.5@EC24_prime_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_prime_resume» e a) (hP : («EC24_vial_resume.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_prime_resume.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_prime_resume.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC24_prime_resume.3» e a3 hs3 p3)
     have p5 := hc4 («tri:EC24_prime_resume.4» e a4 hs4 p4)
     exact «out:EC24_prime_resume.5@EC24_prime_resume.5» e a5 hs5 p5

theorem «out:EC24_needle_pause.2@EC24_needle_pause.2» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_pause.2» e a) (hP : («EC24_vial_pause.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_needle_pause.2@EC24_needle_pause» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_pause» e a) (hP : («EC24_vial_pause.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_needle_pause.1» e a1 hs1 p1)
     exact «out:EC24_needle_pause.2@EC24_needle_pause.2» e a2 hs2 p2

theorem «out:EC24_needle_pause.3@EC24_needle_pause.3» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_pause.3» e a) (hP : («EC24_vial_pause.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧ («long_pause/M» e) (birth snd) :=
  ⟨a, h.2, («EC24_needle_pause.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:EC24_needle_pause.3@EC24_needle_pause» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_pause» e a) (hP : («EC24_vial_pause.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧ («long_pause/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_needle_pause.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_needle_pause.2» e a2 hs2 p2)
     exact «out:EC24_needle_pause.3@EC24_needle_pause.3» e a3 hs3 p3

theorem «out:EC24_needle_resume.3@EC24_needle_resume.3» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_resume.3» e a) (hP : («UC1_13.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_needle_resume.3@EC24_needle_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_resume» e a) (hP : («EC24_vial_resume.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_needle_resume.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_needle_resume.2» e a2 hs2 p2)
     exact «out:EC24_needle_resume.3@EC24_needle_resume.3» e a3 hs3 p3

theorem «out:EC24_needle_resume.5@EC24_needle_resume.5» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_resume.5» e a) (hP : («EC24_vial_resume.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_needle_resume.5@EC24_needle_resume» (e : Env) (a : Occurrence) (h : «sem:EC24_needle_resume» e a) (hP : («EC24_vial_resume.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_needle_resume.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_needle_resume.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC24_needle_resume.3» e a3 hs3 p3)
     have p5 := hc4 («tri:EC24_needle_resume.4» e a4 hs4 p4)
     exact «out:EC24_needle_resume.5@EC24_needle_resume.5» e a5 hs5 p5

theorem «out:EC24_check_okay.2@EC24_check_okay.2» (e : Env) (a : Occurrence) (h : «sem:EC24_check_okay.2» e a) (hP : («UC1_9c.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.begin_infusion (effectiveEnd snd) ∧ (M_UC1_10_display_insert_vial e) (birth snd) :=
  ⟨a, h.2, («EC24_check_okay.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:EC24_check_okay.2@EC24_check_okay» (e : Env) (a : Occurrence) (h : «sem:EC24_check_okay» e a) (hP : («UC1_9c.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.begin_infusion (effectiveEnd snd) ∧ (M_UC1_10_display_insert_vial e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_check_okay.1» e a1 hs1 p1)
     exact «out:EC24_check_okay.2@EC24_check_okay.2» e a2 hs2 p2

theorem «out:EC24_check_okay.4@EC24_check_okay.4» (e : Env) (a : Occurrence) (h : «sem:EC24_check_okay.4» e a) (hP : («UC1_9c.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC24_check_okay.4@EC24_check_okay» (e : Env) (a : Occurrence) (h : «sem:EC24_check_okay» e a) (hP : («UC1_9c.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC24_check_okay.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC24_check_okay.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC24_check_okay.3» e a3 hs3 p3)
     exact «out:EC24_check_okay.4@EC24_check_okay.4» e a4 hs4 p4

theorem «out:UC1_16.2@UC1_16.2» (e : Env) (a : Occurrence) (h : «sem:UC1_16.2» e a) (hP : («UC1_13.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.halt_infusion (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_16.2@UC1_16» (e : Env) (a : Occurrence) (h : «sem:UC1_16» e a) (hP : («UC1_13.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.halt_infusion (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_16.1» e a1 hs1 p1)
     exact «out:UC1_16.2@UC1_16.2» e a2 hs2 p2

theorem «out:UC1_16.4@UC1_16.4» (e : Env) (a : Occurrence) (h : «sem:UC1_16.4» e a) (hP : («UC1_16.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_16.4@UC1_16» (e : Env) (a : Occurrence) (h : «sem:UC1_16» e a) (hP : («UC1_13.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_16.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_16.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_16.3» e a3 hs3 p3)
     exact «out:UC1_16.4@UC1_16.4» e a4 hs4 p4

theorem «out:UC7.2@UC7.2» (e : Env) (a : Occurrence) (h : «sem:UC7.2» e a) (hP : («UC1_12.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.begin_infusion (effectiveEnd snd) ∧ (M_UC1_10_display_insert_vial e) (birth snd) :=
  ⟨a, h.2, («UC7.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:UC7.2@UC7» (e : Env) (a : Occurrence) (h : «sem:UC7» e a) (hP : («UC1_12.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.begin_infusion (effectiveEnd snd) ∧ (M_UC1_10_display_insert_vial e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC7.1» e a1 hs1 p1)
     exact «out:UC7.2@UC7.2» e a2 hs2 p2

theorem «out:UC7.4@UC7.4» (e : Env) (a : Occurrence) (h : «sem:UC7.4» e a) (hP : («UC7.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC7.4@UC7» (e : Env) (a : Occurrence) (h : «sem:UC7» e a) (hP : («UC1_12.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC7.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC7.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC7.3» e a3 hs3 p3)
     exact «out:UC7.4@UC7.4» e a4 hs4 p4

theorem «out:UC5.2@UC5.2» (e : Env) (a : Occurrence) (h : «sem:UC5.2» e a) (hP : («UC1_12.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.begin_infusion (effectiveEnd snd) ∧ (M_UC1_10_display_insert_vial e) (birth snd) :=
  ⟨a, h.2, («UC5.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:UC5.2@UC5» (e : Env) (a : Occurrence) (h : «sem:UC5» e a) (hP : («UC1_12.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.begin_infusion (effectiveEnd snd) ∧ (M_UC1_10_display_insert_vial e) (birth snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC5.1» e a1 hs1 p1)
     exact «out:UC5.2@UC5.2» e a2 hs2 p2

theorem «out:UC5.4@UC5.4» (e : Env) (a : Occurrence) (h : «sem:UC5.4» e a) (hP : («UC5.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC5.4@UC5» (e : Env) (a : Occurrence) (h : «sem:UC5» e a) (hP : («UC1_12.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC5.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC5.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC5.3» e a3 hs3 p3)
     exact «out:UC5.4@UC5.4» e a4 hs4 p4

theorem «out:EC20.3@EC20.3» (e : Env) (a : Occurrence) (h : «sem:EC20.3» e a) (hP : («EC20.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC20.3@EC20» (e : Env) (a : Occurrence) (h : «sem:EC20» e a) (hP : («EC20.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC20.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC20.2» e a2 hs2 p2)
     exact «out:EC20.3@EC20.3» e a3 hs3 p3

theorem «out:EC21.3@EC21.3» (e : Env) (a : Occurrence) (h : «sem:EC21.3» e a) (hP : («EC21.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC21.3@EC21» (e : Env) (a : Occurrence) (h : «sem:EC21» e a) (hP : («EC21.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC21.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC21.2» e a2 hs2 p2)
     exact «out:EC21.3@EC21.3» e a3 hs3 p3

theorem «out:EC13.3@EC13.3» (e : Env) (a : Occurrence) (h : «sem:EC13.3» e a) (hP : («EC13.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC13.3@EC13» (e : Env) (a : Occurrence) (h : «sem:EC13» e a) (hP : («EC13.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC13.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC13.2» e a2 hs2 p2)
     exact «out:EC13.3@EC13.3» e a3 hs3 p3

theorem «out:EC13_stop.2@EC13_stop.2» (e : Env) (a : Occurrence) (h : «sem:EC13_stop.2» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.halt_infusion (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC13_stop.2@EC13_stop» (e : Env) (a : Occurrence) (h : «sem:EC13_stop» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.halt_infusion (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC13_stop.1» e a1 hs1 p1)
     exact «out:EC13_stop.2@EC13_stop.2» e a2 hs2 p2

theorem «out:EC13_stop.4@EC13_stop.4» (e : Env) (a : Occurrence) (h : «sem:EC13_stop.4» e a) (hP : («EC13_stop.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC13_stop.4@EC13_stop» (e : Env) (a : Occurrence) (h : «sem:EC13_stop» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC13_stop.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC13_stop.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC13_stop.3» e a3 hs3 p3)
     exact «out:EC13_stop.4@EC13_stop.4» e a4 hs4 p4

theorem «out:EC13_start.3@EC13_start.3» (e : Env) (a : Occurrence) (h : «sem:EC13_start.3» e a) (hP : («EC13_start.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC13_start.3@EC13_start» (e : Env) (a : Occurrence) (h : «sem:EC13_start» e a) (hP : («EC13_start.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC13_start.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC13_start.2» e a2 hs2 p2)
     exact «out:EC13_start.3@EC13_start.3» e a3 hs3 p3

theorem «out:EC13_low.3@EC13_low.3» (e : Env) (a : Occurrence) (h : «sem:EC13_low.3» e a) (hP : («EC20.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC13_low.3@EC13_low» (e : Env) (a : Occurrence) (h : «sem:EC13_low» e a) (hP : («EC20.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC13_low.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC13_low.2» e a2 hs2 p2)
     exact «out:EC13_low.3@EC13_low.3» e a3 hs3 p3

theorem «out:EC13_empty.3@EC13_empty.3» (e : Env) (a : Occurrence) (h : «sem:EC13_empty.3» e a) (hP : («EC21.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC13_empty.3@EC13_empty» (e : Env) (a : Occurrence) (h : «sem:EC13_empty» e a) (hP : («EC21.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC13_empty.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC13_empty.2» e a2 hs2 p2)
     exact «out:EC13_empty.3@EC13_empty.3» e a3 hs3 p3

theorem «out:EC13_after_stop.3@EC13_after_stop.3» (e : Env) (a : Occurrence) (h : «sem:EC13_after_stop.3» e a) (hP : («EC13.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC13_after_stop.3@EC13_after_stop» (e : Env) (a : Occurrence) (h : «sem:EC13_after_stop» e a) (hP : («EC13.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC13_after_stop.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC13_after_stop.2» e a2 hs2 p2)
     exact «out:EC13_after_stop.3@EC13_after_stop.3» e a3 hs3 p3

theorem «out:EC13_halt.3@EC13_halt.3» (e : Env) (a : Occurrence) (h : «sem:EC13_halt.3» e a) (hP : («EC13_halt.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC13_halt.3@EC13_halt» (e : Env) (a : Occurrence) (h : «sem:EC13_halt» e a) (hP : («EC13_halt.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC13_halt.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC13_halt.2» e a2 hs2 p2)
     exact «out:EC13_halt.3@EC13_halt.3» e a3 hs3 p3

theorem «out:EC20_stop.2@EC20_stop.2» (e : Env) (a : Occurrence) (h : «sem:EC20_stop.2» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.halt_infusion (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC20_stop.2@EC20_stop» (e : Env) (a : Occurrence) (h : «sem:EC20_stop» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.halt_infusion (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC20_stop.1» e a1 hs1 p1)
     exact «out:EC20_stop.2@EC20_stop.2» e a2 hs2 p2

theorem «out:EC20_stop.4@EC20_stop.4» (e : Env) (a : Occurrence) (h : «sem:EC20_stop.4» e a) (hP : («EC13_stop.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC20_stop.4@EC20_stop» (e : Env) (a : Occurrence) (h : «sem:EC20_stop» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC20_stop.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC20_stop.2» e a2 hs2 p2)
     have p4 := hc3 («tri:EC20_stop.3» e a3 hs3 p3)
     exact «out:EC20_stop.4@EC20_stop.4» e a4 hs4 p4

theorem «out:EC20_start.3@EC20_start.3» (e : Env) (a : Occurrence) (h : «sem:EC20_start.3» e a) (hP : («EC13_start.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC20_start.3@EC20_start» (e : Env) (a : Occurrence) (h : «sem:EC20_start» e a) (hP : («EC13_start.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC20_start.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC20_start.2» e a2 hs2 p2)
     exact «out:EC20_start.3@EC20_start.3» e a3 hs3 p3

theorem «out:EC20_empty.3@EC20_empty.3» (e : Env) (a : Occurrence) (h : «sem:EC20_empty.3» e a) (hP : («EC21.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC20_empty.3@EC20_empty» (e : Env) (a : Occurrence) (h : «sem:EC20_empty» e a) (hP : («EC21.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC20_empty.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC20_empty.2» e a2 hs2 p2)
     exact «out:EC20_empty.3@EC20_empty.3» e a3 hs3 p3

theorem «out:EC20_halt.3@EC20_halt.3» (e : Env) (a : Occurrence) (h : «sem:EC20_halt.3» e a) (hP : («EC13_halt.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:EC20_halt.3@EC20_halt» (e : Env) (a : Occurrence) (h : «sem:EC20_halt» e a) (hP : («EC13_halt.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:EC20_halt.1» e a1 hs1 p1)
     have p3 := hc2 («tri:EC20_halt.2» e a2 hs2 p2)
     exact «out:EC20_halt.3@EC20_halt.3» e a3 hs3 p3

theorem «out:KVO.3@KVO.3» (e : Env) (a : Occurrence) (h : «sem:KVO.3» e a) (hP : («KVO.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:KVO.3@KVO» (e : Env) (a : Occurrence) (h : «sem:KVO» e a) (hP : («KVO.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:KVO.1» e a1 hs1 p1)
     have p3 := hc2 («tri:KVO.2» e a2 hs2 p2)
     exact «out:KVO.3@KVO.3» e a3 hs3 p3

theorem «out:KVO_stop.2@KVO_stop.2» (e : Env) (a : Occurrence) (h : «sem:KVO_stop.2» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.halt_infusion (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:KVO_stop.2@KVO_stop» (e : Env) (a : Occurrence) (h : «sem:KVO_stop» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.halt_infusion (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:KVO_stop.1» e a1 hs1 p1)
     exact «out:KVO_stop.2@KVO_stop.2» e a2 hs2 p2

theorem «out:KVO_stop.4@KVO_stop.4» (e : Env) (a : Occurrence) (h : «sem:KVO_stop.4» e a) (hP : («EC13_stop.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:KVO_stop.4@KVO_stop» (e : Env) (a : Occurrence) (h : «sem:KVO_stop» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:KVO_stop.1» e a1 hs1 p1)
     have p3 := hc2 («tri:KVO_stop.2» e a2 hs2 p2)
     have p4 := hc3 («tri:KVO_stop.3» e a3 hs3 p3)
     exact «out:KVO_stop.4@KVO_stop.4» e a4 hs4 p4

theorem «out:KVO_start.3@KVO_start.3» (e : Env) (a : Occurrence) (h : «sem:KVO_start.3» e a) (hP : («EC13_start.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:KVO_start.3@KVO_start» (e : Env) (a : Occurrence) (h : «sem:KVO_start» e a) (hP : («EC13_start.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:KVO_start.1» e a1 hs1 p1)
     have p3 := hc2 («tri:KVO_start.2» e a2 hs2 p2)
     exact «out:KVO_start.3@KVO_start.3» e a3 hs3 p3

theorem «out:KVO_low.3@KVO_low.3» (e : Env) (a : Occurrence) (h : «sem:KVO_low.3» e a) (hP : («EC20.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:KVO_low.3@KVO_low» (e : Env) (a : Occurrence) (h : «sem:KVO_low» e a) (hP : («EC20.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:KVO_low.1» e a1 hs1 p1)
     have p3 := hc2 («tri:KVO_low.2» e a2 hs2 p2)
     exact «out:KVO_low.3@KVO_low.3» e a3 hs3 p3

theorem «out:KVO_empty.3@KVO_empty.3» (e : Env) (a : Occurrence) (h : «sem:KVO_empty.3» e a) (hP : («EC21.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:KVO_empty.3@KVO_empty» (e : Env) (a : Occurrence) (h : «sem:KVO_empty» e a) (hP : («EC21.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:KVO_empty.1» e a1 hs1 p1)
     have p3 := hc2 («tri:KVO_empty.2» e a2 hs2 p2)
     exact «out:KVO_empty.3@KVO_empty.3» e a3 hs3 p3

theorem «out:KVO_halt.3@KVO_halt.3» (e : Env) (a : Occurrence) (h : «sem:KVO_halt.3» e a) (hP : («EC13_halt.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:KVO_halt.3@KVO_halt» (e : Env) (a : Occurrence) (h : «sem:KVO_halt» e a) (hP : («EC13_halt.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:KVO_halt.1» e a1 hs1 p1)
     have p3 := hc2 («tri:KVO_halt.2» e a2 hs2 p2)
     exact «out:KVO_halt.3@KVO_halt.3» e a3 hs3 p3

theorem «out:KVO_after_stop.3@KVO_after_stop.3» (e : Env) (a : Occurrence) (h : «sem:KVO_after_stop.3» e a) (hP : («KVO.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:KVO_after_stop.3@KVO_after_stop» (e : Env) (a : Occurrence) (h : «sem:KVO_after_stop» e a) (hP : («KVO.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:KVO_after_stop.1» e a1 hs1 p1)
     have p3 := hc2 («tri:KVO_after_stop.2» e a2 hs2 p2)
     exact «out:KVO_after_stop.3@KVO_after_stop.3» e a3 hs3 p3

theorem «out:Halt.3@Halt.3» (e : Env) (a : Occurrence) (h : «sem:Halt.3» e a) (hP : («EC13_halt.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:Halt.3@Halt» (e : Env) (a : Occurrence) (h : «sem:Halt» e a) (hP : («EC13_halt.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:Halt.1» e a1 hs1 p1)
     have p3 := hc2 («tri:Halt.2» e a2 hs2 p2)
     exact «out:Halt.3@Halt.3» e a3 hs3 p3

theorem «out:Halt_after_stop.3@Halt_after_stop.3» (e : Env) (a : Occurrence) (h : «sem:Halt_after_stop.3» e a) (hP : («EC13_halt.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:Halt_after_stop.3@Halt_after_stop» (e : Env) (a : Occurrence) (h : «sem:Halt_after_stop» e a) (hP : («EC13_halt.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:Halt_after_stop.1» e a1 hs1 p1)
     have p3 := hc2 («tri:Halt_after_stop.2» e a2 hs2 p2)
     exact «out:Halt_after_stop.3@Halt_after_stop.3» e a3 hs3 p3

theorem «out:UC1_17a.3@UC1_17a.3» (e : Env) (a : Occurrence) (h : «sem:UC1_17a.3» e a) (hP : («UC1_17a.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_17a.3@UC1_17a» (e : Env) (a : Occurrence) (h : «sem:UC1_17a» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_17a.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_17a.2» e a2 hs2 p2)
     exact «out:UC1_17a.3@UC1_17a.3» e a3 hs3 p3

theorem «out:UC1_17.2@UC1_17.2» (e : Env) (a : Occurrence) (h : «sem:UC1_17.2» e a) (hP : («UC1_17.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_17.2@UC1_17» (e : Env) (a : Occurrence) (h : «sem:UC1_17» e a) (hP : (fun _ => True) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_17.1» e a1 hs1 p1)
     exact «out:UC1_17.2@UC1_17.2» e a2 hs2 p2

theorem «out:UC1_17.4@UC1_17.4» (e : Env) (a : Occurrence) (h : «sem:UC1_17.4» e a) (hP : («UC1_1.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.sound_type (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_17.4@UC1_17» (e : Env) (a : Occurrence) (h : «sem:UC1_17» e a) (hP : (fun _ => True) (birth a)) :
    ∃ snd : Occurrence, Occurs e.sound_type (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_17.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_17.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_17.3» e a3 hs3 p3)
     exact «out:UC1_17.4@UC1_17.4» e a4 hs4 p4

theorem «out:UC1_18.3@UC1_18.3» (e : Env) (a : Occurrence) (h : «sem:UC1_18.3» e a) (hP : («UC1_18.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_18.3@UC1_18» (e : Env) (a : Occurrence) (h : «sem:UC1_18» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_18.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_18.2» e a2 hs2 p2)
     exact «out:UC1_18.3@UC1_18.3» e a3 hs3 p3

theorem «out:UC1_18.7@UC1_18.7» (e : Env) (a : Occurrence) (h : «sem:UC1_18.7» e a) (hP : («UC1_18.6/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_18.7@UC1_18» (e : Env) (a : Occurrence) (h : «sem:UC1_18» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, a7, hst, hc1, hc2, hc3, hc4, hc5, hc6, hd, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_18.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_18.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_18.3» e a3 hs3 p3)
     have p5 := hc4 («tri:UC1_18.4» e a4 hs4 p4)
     have p6 := hc5 («tri:UC1_18.5» e a5 hs5 p5)
     have p7 := hc6 («tri:UC1_18.6» e a6 hs6 p6)
     exact «out:UC1_18.7@UC1_18.7» e a7 hs7 p7

theorem «out:UC8_4.3@UC8_4.3» (e : Env) (a : Occurrence) (h : «sem:UC8_4.3» e a) (hP : («UC8_4.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC8_4.3@UC8_4» (e : Env) (a : Occurrence) (h : «sem:UC8_4» e a) (hP : («UC8_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC8_4.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC8_4.2» e a2 hs2 p2)
     exact «out:UC8_4.3@UC8_4.3» e a3 hs3 p3

theorem «out:UC8_4.4@UC8_4.4» (e : Env) (a : Occurrence) (h : «sem:UC8_4.4» e a) (hP : («UC8_4.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.begin_flushing (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC8_4.4@UC8_4» (e : Env) (a : Occurrence) (h : «sem:UC8_4» e a) (hP : («UC8_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.begin_flushing (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC8_4.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC8_4.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC8_4.3» e a3 hs3 p3)
     exact «out:UC8_4.4@UC8_4.4» e a4 hs4 p4

theorem «out:UC8_4.6@UC8_4.6» (e : Env) (a : Occurrence) (h : «sem:UC8_4.6» e a) (hP : («UC8_4.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC8_4.6@UC8_4» (e : Env) (a : Occurrence) (h : «sem:UC8_4» e a) (hP : («UC8_4.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC8_4.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC8_4.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC8_4.3» e a3 hs3 p3)
     have p5 := hc4 («tri:UC8_4.4» e a4 hs4 p4)
     have p6 := hc5 («tri:UC8_4.5» e a5 hs5 p5)
     exact «out:UC8_4.6@UC8_4.6» e a6 hs6 p6

theorem «out:UC8_5.3@UC8_5.3» (e : Env) (a : Occurrence) (h : «sem:UC8_5.3» e a) (hP : («UC8_5.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC8_5.3@UC8_5» (e : Env) (a : Occurrence) (h : «sem:UC8_5» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC8_5.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC8_5.2» e a2 hs2 p2)
     exact «out:UC8_5.3@UC8_5.3» e a3 hs3 p3

theorem «out:UC8_5.4@UC8_5.4» (e : Env) (a : Occurrence) (h : «sem:UC8_5.4» e a) (hP : («UC8_5.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.end_flushing (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC8_5.4@UC8_5» (e : Env) (a : Occurrence) (h : «sem:UC8_5» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.end_flushing (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC8_5.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC8_5.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC8_5.3» e a3 hs3 p3)
     exact «out:UC8_5.4@UC8_5.4» e a4 hs4 p4

theorem «out:UC8_5.6@UC8_5.6» (e : Env) (a : Occurrence) (h : «sem:UC8_5.6» e a) (hP : («UC8_5.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC8_5.6@UC8_5» (e : Env) (a : Occurrence) (h : «sem:UC8_5» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, a6, hst, hc1, hc2, hc3, hc4, hc5, hd, hs1, hs2, hs3, hs4, hs5, hs6⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC8_5.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC8_5.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC8_5.3» e a3 hs3 p3)
     have p5 := hc4 («tri:UC8_5.4» e a4 hs4 p4)
     have p6 := hc5 («tri:UC8_5.5» e a5 hs5 p5)
     exact «out:UC8_5.6@UC8_5.6» e a6 hs6 p6

theorem «out:UC1_19.3@UC1_19.3» (e : Env) (a : Occurrence) (h : «sem:UC1_19.3» e a) (hP : («UC1_19.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_19.3@UC1_19» (e : Env) (a : Occurrence) (h : «sem:UC1_19» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_19.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_19.2» e a2 hs2 p2)
     exact «out:UC1_19.3@UC1_19.3» e a3 hs3 p3

theorem «out:UC1_19.5@UC1_19.5» (e : Env) (a : Occurrence) (h : «sem:UC1_19.5» e a) (hP : («UC1_19.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_19.5@UC1_19» (e : Env) (a : Occurrence) (h : «sem:UC1_19» e a) (hP : («UC1_2.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, a5, hst, hc1, hc2, hc3, hc4, hd, hs1, hs2, hs3, hs4, hs5⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_19.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_19.2» e a2 hs2 p2)
     have p4 := hc3 («tri:UC1_19.3» e a3 hs3 p3)
     have p5 := hc4 («tri:UC1_19.4» e a4 hs4 p4)
     exact «out:UC1_19.5@UC1_19.5» e a5 hs5 p5

theorem «out:UC1_19a.3@UC1_19a.3» (e : Env) (a : Occurrence) (h : «sem:UC1_19a.3» e a) (hP : («UC1_19a.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:UC1_19a.3@UC1_19a» (e : Env) (a : Occurrence) (h : «sem:UC1_19a» e a) (hP : («UC1_19a.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:UC1_19a.1» e a1 hs1 p1)
     have p3 := hc2 («tri:UC1_19a.2» e a2 hs2 p2)
     exact «out:UC1_19a.3@UC1_19a.3» e a3 hs3 p3

end

/-! ## Its state machine -/

inductive State | UC1_1_press_power_switch | EC4_POST | EC4_POST_fail | UC1_17_display_remove_needle | UC1_2_make_sound | UC1_3_display_scan_badge | EC17_audio_fail | UC1_3_do_scan | UC1_4_authenticate_clinician | UC1_5_display_scan_wristband | EC14_clinician_authentication_fail | UC1_6_authenticate_patient | UC1_7_display_scan_Rx | EC15_patient_authentication_fail | UC1_8_authenticate_Rx | UC1_9_drug_check | EC16_Rx_authentication_fail | UC1_9_drug_not_in_library | EC3_hard_limit_fail | EC2_soft_limit_rejected | UC1_10_display_insert_vial | UC1_11_display_attach_tube | UC1_12_display_prime_pump | UC1_12_prime_start | UC1_13_display_insert_needle | EC6_display_priming_fail | UC1_15_continue_basal | EC24_wristband | EC24_label | EC24_check | EC24_vial | EC24_prime | EC24_needle | UC1_16_stop_button_pressed | EC20_KVO_until_stop | EC13_KVO_until_stop | KVO_until_stop | UC1_17_remove_needle | UC8_2_display_replace_vial | UC8_5_flushing | UC1_18_display_remove_vial | UC1_19_display_turn_off_pump | Power_Down

inductive Trans
  | UC1_1
  | EC4
  | EC4a
  | EC4b
  | UC1_2
  | EC17
  | EC17a_stop_button_pressed
  | EC17a_timeout
  | UC1_3
  | UC1_3a
  | UC1_3_rescan
  | UC1_4
  | EC14
  | EC14a_stop_button_pressed
  | EC14a_timeout
  | UC1_5
  | UC1_6
  | EC15
  | EC15a_stop_button_pressed
  | EC15a_timeout
  | UC1_7
  | UC1_8
  | EC16
  | EC16a_stop_button_pressed
  | EC16a_timeout
  | UC1_9a
  | UC1_9b_stop_button_pressed
  | UC1_9b_timeout
  | EC3
  | EC3a_stop_button_pressed
  | EC3a_timeout
  | EC2
  | EC2a_stop_button_pressed
  | EC2a_timeout
  | UC1_9c
  | UC1_10
  | UC1_11
  | UC1_12
  | UC1_13
  | EC6
  | EC6a_stop_button_pressed
  | EC6a_timeout
  | UC1_15
  | EC24_wristband_pause
  | EC24_wristband_resume
  | EC24_wristband_scan
  | EC24_wristband_fail
  | EC24_label_pause
  | EC24_label_resume
  | EC24_label_scan
  | EC24_label_fail
  | EC24_check_pause
  | EC24_check_resume
  | EC24_vial_pause
  | EC24_vial_resume
  | EC24_vial_door
  | EC24_prime_pause
  | EC24_prime_resume
  | EC24_prime_start
  | EC24_needle_pause
  | EC24_needle_resume
  | EC24_needle_start
  | EC24_check_okay
  | UC1_16
  | UC7
  | UC5
  | EC20
  | EC21
  | EC13
  | EC13_stop
  | EC13_start
  | EC13_low
  | EC13_empty
  | EC13_after_stop
  | EC13_halt
  | EC20_stop
  | EC20_start
  | EC20_empty
  | EC20_halt
  | KVO
  | KVO_stop
  | KVO_start
  | KVO_low
  | KVO_empty
  | KVO_halt
  | KVO_after_stop
  | Halt
  | Halt_after_stop
  | UC1_17a
  | UC1_17
  | UC1_18
  | UC8_4
  | UC8_5
  | UC1_19
  | UC1_19a

def assertion (e : Env) : State → Condition
  | .UC1_1_press_power_switch => (fun _ => True)
  | .EC4_POST => (fun _ => True)
  | .EC4_POST_fail => (fun _ => True)
  | .UC1_17_display_remove_needle => (fun _ => True)
  | .UC1_2_make_sound => (fun _ => True)
  | .UC1_3_display_scan_badge => (fun _ => True)
  | .EC17_audio_fail => (fun _ => True)
  | .UC1_3_do_scan => (fun _ => True)
  | .UC1_4_authenticate_clinician => (fun _ => True)
  | .UC1_5_display_scan_wristband => (fun _ => True)
  | .EC14_clinician_authentication_fail => (fun _ => True)
  | .UC1_6_authenticate_patient => (fun _ => True)
  | .UC1_7_display_scan_Rx => (fun _ => True)
  | .EC15_patient_authentication_fail => (fun _ => True)
  | .UC1_8_authenticate_Rx => (fun _ => True)
  | .UC1_9_drug_check => (fun _ => True)
  | .EC16_Rx_authentication_fail => (fun _ => True)
  | .UC1_9_drug_not_in_library => (fun _ => True)
  | .EC3_hard_limit_fail => (fun _ => True)
  | .EC2_soft_limit_rejected => (fun _ => True)
  | .UC1_10_display_insert_vial => (M_UC1_10_display_insert_vial e)
  | .UC1_11_display_attach_tube => (M_UC1_10_display_insert_vial e)
  | .UC1_12_display_prime_pump => (M_UC1_10_display_insert_vial e)
  | .UC1_12_prime_start => (M_UC1_10_display_insert_vial e)
  | .UC1_13_display_insert_needle => (M_UC1_10_display_insert_vial e)
  | .EC6_display_priming_fail => (fun _ => True)
  | .UC1_15_continue_basal => (M_UC1_10_display_insert_vial e)
  | .EC24_wristband => (fun _ => True)
  | .EC24_label => (fun _ => True)
  | .EC24_check => (fun _ => True)
  | .EC24_vial => (M_UC1_10_display_insert_vial e)
  | .EC24_prime => (M_UC1_10_display_insert_vial e)
  | .EC24_needle => (M_UC1_10_display_insert_vial e)
  | .UC1_16_stop_button_pressed => (M_UC1_10_display_insert_vial e)
  | .EC20_KVO_until_stop => (fun _ => True)
  | .EC13_KVO_until_stop => (fun _ => True)
  | .KVO_until_stop => (fun _ => True)
  | .UC1_17_remove_needle => (fun _ => True)
  | .UC8_2_display_replace_vial => (fun _ => True)
  | .UC8_5_flushing => (fun _ => True)
  | .UC1_18_display_remove_vial => (fun _ => True)
  | .UC1_19_display_turn_off_pump => (fun _ => True)
  | .Power_Down => (fun _ => True)

def source : Trans → State
  | .UC1_1 => .UC1_1_press_power_switch
  | .EC4 => .EC4_POST
  | .EC4a => .EC4_POST_fail
  | .EC4b => .EC4_POST
  | .UC1_2 => .UC1_2_make_sound
  | .EC17 => .UC1_2_make_sound
  | .EC17a_stop_button_pressed => .EC17_audio_fail
  | .EC17a_timeout => .EC17_audio_fail
  | .UC1_3 => .UC1_3_display_scan_badge
  | .UC1_3a => .UC1_3_do_scan
  | .UC1_3_rescan => .UC1_3_do_scan
  | .UC1_4 => .UC1_4_authenticate_clinician
  | .EC14 => .UC1_4_authenticate_clinician
  | .EC14a_stop_button_pressed => .EC14_clinician_authentication_fail
  | .EC14a_timeout => .EC14_clinician_authentication_fail
  | .UC1_5 => .UC1_5_display_scan_wristband
  | .UC1_6 => .UC1_6_authenticate_patient
  | .EC15 => .UC1_6_authenticate_patient
  | .EC15a_stop_button_pressed => .EC15_patient_authentication_fail
  | .EC15a_timeout => .EC15_patient_authentication_fail
  | .UC1_7 => .UC1_7_display_scan_Rx
  | .UC1_8 => .UC1_8_authenticate_Rx
  | .EC16 => .UC1_8_authenticate_Rx
  | .EC16a_stop_button_pressed => .EC16_Rx_authentication_fail
  | .EC16a_timeout => .EC16_Rx_authentication_fail
  | .UC1_9a => .UC1_9_drug_check
  | .UC1_9b_stop_button_pressed => .UC1_9_drug_not_in_library
  | .UC1_9b_timeout => .UC1_9_drug_not_in_library
  | .EC3 => .UC1_9_drug_check
  | .EC3a_stop_button_pressed => .EC3_hard_limit_fail
  | .EC3a_timeout => .EC3_hard_limit_fail
  | .EC2 => .UC1_9_drug_check
  | .EC2a_stop_button_pressed => .EC2_soft_limit_rejected
  | .EC2a_timeout => .EC2_soft_limit_rejected
  | .UC1_9c => .UC1_9_drug_check
  | .UC1_10 => .UC1_10_display_insert_vial
  | .UC1_11 => .UC1_11_display_attach_tube
  | .UC1_12 => .UC1_12_display_prime_pump
  | .UC1_13 => .UC1_12_prime_start
  | .EC6 => .UC1_12_prime_start
  | .EC6a_stop_button_pressed => .EC6_display_priming_fail
  | .EC6a_timeout => .EC6_display_priming_fail
  | .UC1_15 => .UC1_13_display_insert_needle
  | .EC24_wristband_pause => .UC1_5_display_scan_wristband
  | .EC24_wristband_resume => .EC24_wristband
  | .EC24_wristband_scan => .EC24_wristband
  | .EC24_wristband_fail => .EC24_wristband
  | .EC24_label_pause => .UC1_7_display_scan_Rx
  | .EC24_label_resume => .EC24_label
  | .EC24_label_scan => .EC24_label
  | .EC24_label_fail => .EC24_label
  | .EC24_check_pause => .UC1_9_drug_check
  | .EC24_check_resume => .EC24_check
  | .EC24_vial_pause => .UC1_10_display_insert_vial
  | .EC24_vial_resume => .EC24_vial
  | .EC24_vial_door => .EC24_vial
  | .EC24_prime_pause => .UC1_12_display_prime_pump
  | .EC24_prime_resume => .EC24_prime
  | .EC24_prime_start => .EC24_prime
  | .EC24_needle_pause => .UC1_13_display_insert_needle
  | .EC24_needle_resume => .EC24_needle
  | .EC24_needle_start => .EC24_needle
  | .EC24_check_okay => .EC24_check
  | .UC1_16 => .UC1_15_continue_basal
  | .UC7 => .UC1_16_stop_button_pressed
  | .UC5 => .UC1_15_continue_basal
  | .EC20 => .UC1_15_continue_basal
  | .EC21 => .UC1_15_continue_basal
  | .EC13 => .UC1_15_continue_basal
  | .EC13_stop => .EC13_KVO_until_stop
  | .EC13_start => .EC13_KVO_until_stop
  | .EC13_low => .EC13_KVO_until_stop
  | .EC13_empty => .EC13_KVO_until_stop
  | .EC13_after_stop => .UC1_16_stop_button_pressed
  | .EC13_halt => .EC13_KVO_until_stop
  | .EC20_stop => .EC20_KVO_until_stop
  | .EC20_start => .EC20_KVO_until_stop
  | .EC20_empty => .EC20_KVO_until_stop
  | .EC20_halt => .EC20_KVO_until_stop
  | .KVO => .UC1_15_continue_basal
  | .KVO_stop => .KVO_until_stop
  | .KVO_start => .KVO_until_stop
  | .KVO_low => .KVO_until_stop
  | .KVO_empty => .KVO_until_stop
  | .KVO_halt => .KVO_until_stop
  | .KVO_after_stop => .UC1_16_stop_button_pressed
  | .Halt => .UC1_15_continue_basal
  | .Halt_after_stop => .UC1_16_stop_button_pressed
  | .UC1_17a => .UC1_16_stop_button_pressed
  | .UC1_17 => .UC1_17_display_remove_needle
  | .UC1_18 => .UC1_17_remove_needle
  | .UC8_4 => .UC8_2_display_replace_vial
  | .UC8_5 => .UC8_5_flushing
  | .UC1_19 => .UC1_18_display_remove_vial
  | .UC1_19a => .UC1_19_display_turn_off_pump

def target : Trans → State
  | .UC1_1 => .EC4_POST
  | .EC4 => .EC4_POST_fail
  | .EC4a => .UC1_17_display_remove_needle
  | .EC4b => .UC1_2_make_sound
  | .UC1_2 => .UC1_3_display_scan_badge
  | .EC17 => .EC17_audio_fail
  | .EC17a_stop_button_pressed => .UC1_17_display_remove_needle
  | .EC17a_timeout => .UC1_17_display_remove_needle
  | .UC1_3 => .UC1_3_do_scan
  | .UC1_3a => .UC1_4_authenticate_clinician
  | .UC1_3_rescan => .UC1_3_do_scan
  | .UC1_4 => .UC1_5_display_scan_wristband
  | .EC14 => .EC14_clinician_authentication_fail
  | .EC14a_stop_button_pressed => .UC1_17_display_remove_needle
  | .EC14a_timeout => .UC1_17_display_remove_needle
  | .UC1_5 => .UC1_6_authenticate_patient
  | .UC1_6 => .UC1_7_display_scan_Rx
  | .EC15 => .EC15_patient_authentication_fail
  | .EC15a_stop_button_pressed => .UC1_17_display_remove_needle
  | .EC15a_timeout => .UC1_17_display_remove_needle
  | .UC1_7 => .UC1_8_authenticate_Rx
  | .UC1_8 => .UC1_9_drug_check
  | .EC16 => .EC16_Rx_authentication_fail
  | .EC16a_stop_button_pressed => .UC1_17_display_remove_needle
  | .EC16a_timeout => .UC1_17_display_remove_needle
  | .UC1_9a => .UC1_9_drug_not_in_library
  | .UC1_9b_stop_button_pressed => .UC1_17_display_remove_needle
  | .UC1_9b_timeout => .UC1_17_display_remove_needle
  | .EC3 => .EC3_hard_limit_fail
  | .EC3a_stop_button_pressed => .UC1_17_display_remove_needle
  | .EC3a_timeout => .UC1_17_display_remove_needle
  | .EC2 => .EC2_soft_limit_rejected
  | .EC2a_stop_button_pressed => .UC1_17_display_remove_needle
  | .EC2a_timeout => .UC1_17_display_remove_needle
  | .UC1_9c => .UC1_10_display_insert_vial
  | .UC1_10 => .UC1_11_display_attach_tube
  | .UC1_11 => .UC1_12_display_prime_pump
  | .UC1_12 => .UC1_12_prime_start
  | .UC1_13 => .UC1_13_display_insert_needle
  | .EC6 => .EC6_display_priming_fail
  | .EC6a_stop_button_pressed => .UC1_17_display_remove_needle
  | .EC6a_timeout => .UC1_17_display_remove_needle
  | .UC1_15 => .UC1_15_continue_basal
  | .EC24_wristband_pause => .EC24_wristband
  | .EC24_wristband_resume => .UC1_5_display_scan_wristband
  | .EC24_wristband_scan => .EC24_wristband
  | .EC24_wristband_fail => .EC24_wristband
  | .EC24_label_pause => .EC24_label
  | .EC24_label_resume => .UC1_7_display_scan_Rx
  | .EC24_label_scan => .EC24_label
  | .EC24_label_fail => .EC24_label
  | .EC24_check_pause => .EC24_check
  | .EC24_check_resume => .UC1_9_drug_check
  | .EC24_vial_pause => .EC24_vial
  | .EC24_vial_resume => .UC1_10_display_insert_vial
  | .EC24_vial_door => .EC24_vial
  | .EC24_prime_pause => .EC24_prime
  | .EC24_prime_resume => .UC1_12_display_prime_pump
  | .EC24_prime_start => .EC24_prime
  | .EC24_needle_pause => .EC24_needle
  | .EC24_needle_resume => .UC1_13_display_insert_needle
  | .EC24_needle_start => .EC24_needle
  | .EC24_check_okay => .EC24_vial
  | .UC1_16 => .UC1_16_stop_button_pressed
  | .UC7 => .UC1_15_continue_basal
  | .UC5 => .UC1_15_continue_basal
  | .EC20 => .EC20_KVO_until_stop
  | .EC21 => .UC1_17_display_remove_needle
  | .EC13 => .EC13_KVO_until_stop
  | .EC13_stop => .UC1_17_display_remove_needle
  | .EC13_start => .EC13_KVO_until_stop
  | .EC13_low => .EC13_KVO_until_stop
  | .EC13_empty => .EC13_KVO_until_stop
  | .EC13_after_stop => .UC1_17_display_remove_needle
  | .EC13_halt => .UC1_17_display_remove_needle
  | .EC20_stop => .UC1_17_display_remove_needle
  | .EC20_start => .EC20_KVO_until_stop
  | .EC20_empty => .EC20_KVO_until_stop
  | .EC20_halt => .UC1_17_display_remove_needle
  | .KVO => .KVO_until_stop
  | .KVO_stop => .UC1_17_display_remove_needle
  | .KVO_start => .KVO_until_stop
  | .KVO_low => .KVO_until_stop
  | .KVO_empty => .KVO_until_stop
  | .KVO_halt => .UC1_17_display_remove_needle
  | .KVO_after_stop => .UC1_17_display_remove_needle
  | .Halt => .UC1_17_display_remove_needle
  | .Halt_after_stop => .UC1_17_display_remove_needle
  | .UC1_17a => .UC1_17_display_remove_needle
  | .UC1_17 => .UC1_17_remove_needle
  | .UC1_18 => .UC8_2_display_replace_vial
  | .UC8_4 => .UC8_5_flushing
  | .UC8_5 => .UC1_18_display_remove_vial
  | .UC1_19 => .UC1_19_display_turn_off_pump
  | .UC1_19a => .Power_Down

def condition (e : Env) : Trans → Occurrence → Condition
  | .UC1_1, _ => (fun _ => True)
  | .EC4, o => (X_EC4 e o)
  | .EC4a, o => (X_EC4a e o)
  | .EC4b, o => (X_EC4b e o)
  | .UC1_2, o => (X_UC1_2 e o)
  | .EC17, o => (X_EC17 e o)
  | .EC17a_stop_button_pressed, o => (X_EC17a_stop_button_pressed e o)
  | .EC17a_timeout, o => (X_EC17a_timeout e o)
  | .UC1_3, _ => (fun _ => True)
  | .UC1_3a, o => (X_UC1_3a e o)
  | .UC1_3_rescan, o => (X_UC1_3_rescan e o)
  | .UC1_4, o => (X_UC1_4 e o)
  | .EC14, o => (X_EC14 e o)
  | .EC14a_stop_button_pressed, o => (X_EC14a_stop_button_pressed e o)
  | .EC14a_timeout, o => (X_EC14a_timeout e o)
  | .UC1_5, o => (X_UC1_5 e o)
  | .UC1_6, o => (X_UC1_6 e o)
  | .EC15, o => (X_EC15 e o)
  | .EC15a_stop_button_pressed, o => (X_EC15a_stop_button_pressed e o)
  | .EC15a_timeout, o => (X_EC15a_timeout e o)
  | .UC1_7, o => (X_UC1_7 e o)
  | .UC1_8, o => (X_UC1_8 e o)
  | .EC16, o => (X_EC16 e o)
  | .EC16a_stop_button_pressed, o => (X_EC16a_stop_button_pressed e o)
  | .EC16a_timeout, o => (X_EC16a_timeout e o)
  | .UC1_9a, o => (X_UC1_9a e o)
  | .UC1_9b_stop_button_pressed, o => (X_UC1_9b_stop_button_pressed e o)
  | .UC1_9b_timeout, o => (X_UC1_9b_timeout e o)
  | .EC3, o => (X_EC3 e o)
  | .EC3a_stop_button_pressed, o => (X_EC3a_stop_button_pressed e o)
  | .EC3a_timeout, o => (X_EC3a_timeout e o)
  | .EC2, o => (X_EC2 e o)
  | .EC2a_stop_button_pressed, o => (X_EC2a_stop_button_pressed e o)
  | .EC2a_timeout, o => (X_EC2a_timeout e o)
  | .UC1_9c, o => (X_UC1_9c e o)
  | .UC1_10, o => (X_UC1_10 e o)
  | .UC1_11, o => (X_UC1_11 e o)
  | .UC1_12, o => (X_UC1_12 e o)
  | .UC1_13, o => (X_UC1_13 e o)
  | .EC6, o => (X_EC6 e o)
  | .EC6a_stop_button_pressed, o => (X_EC6a_stop_button_pressed e o)
  | .EC6a_timeout, o => (X_EC6a_timeout e o)
  | .UC1_15, o => (X_UC1_15 e o)
  | .EC24_wristband_pause, o => (X_EC24_wristband_pause e o)
  | .EC24_wristband_resume, o => (X_EC24_wristband_resume e o)
  | .EC24_wristband_scan, o => (X_EC24_wristband_scan e o)
  | .EC24_wristband_fail, o => (X_EC24_wristband_fail e o)
  | .EC24_label_pause, o => (X_EC24_label_pause e o)
  | .EC24_label_resume, o => (X_EC24_label_resume e o)
  | .EC24_label_scan, o => (X_EC24_label_scan e o)
  | .EC24_label_fail, o => (X_EC24_label_fail e o)
  | .EC24_check_pause, o => (X_EC24_check_pause e o)
  | .EC24_check_resume, o => (X_EC24_check_resume e o)
  | .EC24_vial_pause, o => (X_EC24_vial_pause e o)
  | .EC24_vial_resume, o => (X_EC24_vial_resume e o)
  | .EC24_vial_door, o => (X_EC24_vial_door e o)
  | .EC24_prime_pause, o => (X_EC24_prime_pause e o)
  | .EC24_prime_resume, o => (X_EC24_prime_resume e o)
  | .EC24_prime_start, o => (X_EC24_prime_start e o)
  | .EC24_needle_pause, o => (X_EC24_needle_pause e o)
  | .EC24_needle_resume, o => (X_EC24_needle_resume e o)
  | .EC24_needle_start, o => (X_EC24_needle_start e o)
  | .EC24_check_okay, o => (X_EC24_check_okay e o)
  | .UC1_16, o => (X_UC1_16 e o)
  | .UC7, o => (X_UC7 e o)
  | .UC5, o => (X_UC5 e o)
  | .EC20, o => (X_EC20 e o)
  | .EC21, o => (X_EC21 e o)
  | .EC13, o => (X_EC13 e o)
  | .EC13_stop, o => (X_EC13_stop e o)
  | .EC13_start, o => (X_EC13_start e o)
  | .EC13_low, o => (X_EC13_low e o)
  | .EC13_empty, o => (X_EC13_empty e o)
  | .EC13_after_stop, o => (X_EC13_after_stop e o)
  | .EC13_halt, o => (X_EC13_halt e o)
  | .EC20_stop, o => (X_EC20_stop e o)
  | .EC20_start, o => (X_EC20_start e o)
  | .EC20_empty, o => (X_EC20_empty e o)
  | .EC20_halt, o => (X_EC20_halt e o)
  | .KVO, o => (X_KVO e o)
  | .KVO_stop, o => (X_KVO_stop e o)
  | .KVO_start, o => (X_KVO_start e o)
  | .KVO_low, o => (X_KVO_low e o)
  | .KVO_empty, o => (X_KVO_empty e o)
  | .KVO_halt, o => (X_KVO_halt e o)
  | .KVO_after_stop, o => (X_KVO_after_stop e o)
  | .Halt, o => (X_Halt e o)
  | .Halt_after_stop, o => (X_Halt_after_stop e o)
  | .UC1_17a, o => (X_UC1_17a e o)
  | .UC1_17, _ => (fun _ => True)
  | .UC1_18, o => (X_UC1_18 e o)
  | .UC8_4, o => (X_UC8_4 e o)
  | .UC8_5, o => (X_UC8_5 e o)
  | .UC1_19, o => (X_UC1_19 e o)
  | .UC1_19a, o => (X_UC1_19a e o)

def complete : State → Prop
  | .UC1_1_press_power_switch => False
  | .EC4_POST => True
  | .EC4_POST_fail => True
  | .UC1_17_display_remove_needle => False
  | .UC1_2_make_sound => True
  | .UC1_3_display_scan_badge => False
  | .EC17_audio_fail => True
  | .UC1_3_do_scan => True
  | .UC1_4_authenticate_clinician => True
  | .UC1_5_display_scan_wristband => True
  | .EC14_clinician_authentication_fail => True
  | .UC1_6_authenticate_patient => True
  | .UC1_7_display_scan_Rx => True
  | .EC15_patient_authentication_fail => True
  | .UC1_8_authenticate_Rx => True
  | .UC1_9_drug_check => True
  | .EC16_Rx_authentication_fail => True
  | .UC1_9_drug_not_in_library => True
  | .EC3_hard_limit_fail => True
  | .EC2_soft_limit_rejected => True
  | .UC1_10_display_insert_vial => True
  | .UC1_11_display_attach_tube => True
  | .UC1_12_display_prime_pump => True
  | .UC1_12_prime_start => True
  | .UC1_13_display_insert_needle => True
  | .EC6_display_priming_fail => True
  | .UC1_15_continue_basal => True
  | .EC24_wristband => True
  | .EC24_label => True
  | .EC24_check => True
  | .EC24_vial => True
  | .EC24_prime => True
  | .EC24_needle => True
  | .UC1_16_stop_button_pressed => True
  | .EC20_KVO_until_stop => True
  | .EC13_KVO_until_stop => True
  | .KVO_until_stop => True
  | .UC1_17_remove_needle => True
  | .UC8_2_display_replace_vial => True
  | .UC8_5_flushing => True
  | .UC1_18_display_remove_vial => True
  | .UC1_19_display_turn_off_pump => True
  | .Power_Down => False

def execution : State → Prop
  | .UC1_1_press_power_switch => True
  | .EC4_POST => False
  | .EC4_POST_fail => False
  | .UC1_17_display_remove_needle => True
  | .UC1_2_make_sound => False
  | .UC1_3_display_scan_badge => True
  | .EC17_audio_fail => False
  | .UC1_3_do_scan => False
  | .UC1_4_authenticate_clinician => False
  | .UC1_5_display_scan_wristband => False
  | .EC14_clinician_authentication_fail => False
  | .UC1_6_authenticate_patient => False
  | .UC1_7_display_scan_Rx => False
  | .EC15_patient_authentication_fail => False
  | .UC1_8_authenticate_Rx => False
  | .UC1_9_drug_check => False
  | .EC16_Rx_authentication_fail => False
  | .UC1_9_drug_not_in_library => False
  | .EC3_hard_limit_fail => False
  | .EC2_soft_limit_rejected => False
  | .UC1_10_display_insert_vial => False
  | .UC1_11_display_attach_tube => False
  | .UC1_12_display_prime_pump => False
  | .UC1_12_prime_start => False
  | .UC1_13_display_insert_needle => False
  | .EC6_display_priming_fail => False
  | .UC1_15_continue_basal => False
  | .EC24_wristband => False
  | .EC24_label => False
  | .EC24_check => False
  | .EC24_vial => False
  | .EC24_prime => False
  | .EC24_needle => False
  | .UC1_16_stop_button_pressed => False
  | .EC20_KVO_until_stop => False
  | .EC13_KVO_until_stop => False
  | .KVO_until_stop => False
  | .UC1_17_remove_needle => False
  | .UC8_2_display_replace_vial => False
  | .UC8_5_flushing => False
  | .UC1_18_display_remove_vial => False
  | .UC1_19_display_turn_off_pump => False
  | .Power_Down => False

/-- What a performance `a` of each transition does:  its effect `eff`, what its precondition
gives at the dispatch carried to `eff`'s start, and what each of `eff`'s actions does. -/
def performs (e : Env) : Trans → Occurrence → Occurrence → Prop
  | .UC1_1, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_1» e eff
  | .EC4, _, a => ∃ eff : Occurrence, CarryTest («EC4.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC4» e eff
  | .EC4a, _, a => ∃ eff : Occurrence, CarryTest («UC1_1.3/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC4a» e eff
  | .EC4b, _, a => ∃ eff : Occurrence, CarryTest («EC4b.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC4b» e eff
  | .UC1_2, _, a => ∃ eff : Occurrence, CarryTest («UC1_2.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_2» e eff
  | .EC17, _, a => ∃ eff : Occurrence, CarryTest («EC17.1/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC17» e eff
  | .EC17a_stop_button_pressed, _, a => ∃ eff : Occurrence, CarryTest («UC1_2.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC17a_stop_button_pressed» e eff
  | .EC17a_timeout, _, a => ∃ eff : Occurrence, CarryTest («EC4a.3/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC17a_timeout» e eff
  | .UC1_3, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_3» e eff
  | .UC1_3a, _, a => ∃ eff : Occurrence, CarryTest («UC1_3a.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_3a» e eff
  | .UC1_3_rescan, _, a => ∃ eff : Occurrence, CarryTest («UC1_3_rescan.1/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_3_rescan» e eff
  | .UC1_4, _, a => ∃ eff : Occurrence, CarryTest («UC1_4.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_4» e eff
  | .EC14, _, a => ∃ eff : Occurrence, CarryTest («EC14.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC14» e eff
  | .EC14a_stop_button_pressed, _, a => ∃ eff : Occurrence, CarryTest («UC1_2.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC14a_stop_button_pressed» e eff
  | .EC14a_timeout, _, a => ∃ eff : Occurrence, CarryTest («EC4a.3/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC14a_timeout» e eff
  | .UC1_5, _, a => ∃ eff : Occurrence, CarryTest («UC1_3a.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_5» e eff
  | .UC1_6, _, a => ∃ eff : Occurrence, CarryTest («UC1_4.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_6» e eff
  | .EC15, _, a => ∃ eff : Occurrence, CarryTest («EC14.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC15» e eff
  | .EC15a_stop_button_pressed, _, a => ∃ eff : Occurrence, CarryTest («UC1_2.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC15a_stop_button_pressed» e eff
  | .EC15a_timeout, _, a => ∃ eff : Occurrence, CarryTest («EC4a.3/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC15a_timeout» e eff
  | .UC1_7, _, a => ∃ eff : Occurrence, CarryTest («UC1_3a.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_7» e eff
  | .UC1_8, _, a => ∃ eff : Occurrence, CarryTest («UC1_4.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_8» e eff
  | .EC16, _, a => ∃ eff : Occurrence, CarryTest («EC14.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC16» e eff
  | .EC16a_stop_button_pressed, _, a => ∃ eff : Occurrence, CarryTest («UC1_2.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC16a_stop_button_pressed» e eff
  | .EC16a_timeout, _, a => ∃ eff : Occurrence, CarryTest («EC4a.3/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC16a_timeout» e eff
  | .UC1_9a, _, a => ∃ eff : Occurrence, CarryTest («UC1_9a.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_9a» e eff
  | .UC1_9b_stop_button_pressed, _, a => ∃ eff : Occurrence, CarryTest («UC1_2.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_9b_stop_button_pressed» e eff
  | .UC1_9b_timeout, _, a => ∃ eff : Occurrence, CarryTest («EC4a.3/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_9b_timeout» e eff
  | .EC3, _, a => ∃ eff : Occurrence, CarryTest («EC3.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC3» e eff
  | .EC3a_stop_button_pressed, _, a => ∃ eff : Occurrence, CarryTest («UC1_2.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC3a_stop_button_pressed» e eff
  | .EC3a_timeout, _, a => ∃ eff : Occurrence, CarryTest («EC4a.3/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC3a_timeout» e eff
  | .EC2, _, a => ∃ eff : Occurrence, CarryTest («EC2.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC2» e eff
  | .EC2a_stop_button_pressed, _, a => ∃ eff : Occurrence, CarryTest («UC1_2.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC2a_stop_button_pressed» e eff
  | .EC2a_timeout, _, a => ∃ eff : Occurrence, CarryTest («EC4a.3/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC2a_timeout» e eff
  | .UC1_9c, _, a => ∃ eff : Occurrence, CarryTest («UC1_9c.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_9c» e eff
  | .UC1_10, _, a => ∃ eff : Occurrence, CarryTest («UC1_10.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_10» e eff
  | .UC1_11, _, a => ∃ eff : Occurrence, CarryTest («UC1_11.1/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_11» e eff
  | .UC1_12, _, a => ∃ eff : Occurrence, CarryTest («UC1_12.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_12» e eff
  | .UC1_13, _, a => ∃ eff : Occurrence, CarryTest («UC1_13.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_13» e eff
  | .EC6, _, a => ∃ eff : Occurrence, CarryTest («EC6.1/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC6» e eff
  | .EC6a_stop_button_pressed, _, a => ∃ eff : Occurrence, CarryTest («UC1_2.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC6a_stop_button_pressed» e eff
  | .EC6a_timeout, _, a => ∃ eff : Occurrence, CarryTest («EC4a.3/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC6a_timeout» e eff
  | .UC1_15, _, a => ∃ eff : Occurrence, CarryTest («UC1_12.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_15» e eff
  | .EC24_wristband_pause, _, a => ∃ eff : Occurrence, CarryTest («EC24_wristband_pause.1/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_wristband_pause» e eff
  | .EC24_wristband_resume, _, a => ∃ eff : Occurrence, CarryTest («UC1_4.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_wristband_resume» e eff
  | .EC24_wristband_scan, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_wristband_scan» e eff
  | .EC24_wristband_fail, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_wristband_fail» e eff
  | .EC24_label_pause, _, a => ∃ eff : Occurrence, CarryTest («EC24_wristband_pause.1/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_label_pause» e eff
  | .EC24_label_resume, _, a => ∃ eff : Occurrence, CarryTest («UC1_4.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_label_resume» e eff
  | .EC24_label_scan, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_label_scan» e eff
  | .EC24_label_fail, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_label_fail» e eff
  | .EC24_check_pause, _, a => ∃ eff : Occurrence, CarryTest («EC24_wristband_pause.1/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_check_pause» e eff
  | .EC24_check_resume, _, a => ∃ eff : Occurrence, CarryTest («UC1_4.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_check_resume» e eff
  | .EC24_vial_pause, _, a => ∃ eff : Occurrence, CarryTest («EC24_vial_pause.1/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_vial_pause» e eff
  | .EC24_vial_resume, _, a => ∃ eff : Occurrence, CarryTest («EC24_vial_resume.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_vial_resume» e eff
  | .EC24_vial_door, _, a => ∃ eff : Occurrence, CarryTest («UC1_10.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_vial_door» e eff
  | .EC24_prime_pause, _, a => ∃ eff : Occurrence, CarryTest («EC24_vial_pause.1/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_prime_pause» e eff
  | .EC24_prime_resume, _, a => ∃ eff : Occurrence, CarryTest («EC24_vial_resume.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_prime_resume» e eff
  | .EC24_prime_start, _, a => ∃ eff : Occurrence, CarryTest («UC1_12.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_prime_start» e eff
  | .EC24_needle_pause, _, a => ∃ eff : Occurrence, CarryTest («EC24_vial_pause.1/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_needle_pause» e eff
  | .EC24_needle_resume, _, a => ∃ eff : Occurrence, CarryTest («EC24_vial_resume.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_needle_resume» e eff
  | .EC24_needle_start, _, a => ∃ eff : Occurrence, CarryTest («UC1_12.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_needle_start» e eff
  | .EC24_check_okay, _, a => ∃ eff : Occurrence, CarryTest («UC1_9c.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC24_check_okay» e eff
  | .UC1_16, _, a => ∃ eff : Occurrence, CarryTest («UC1_13.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_16» e eff
  | .UC7, _, a => ∃ eff : Occurrence, CarryTest («UC1_12.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC7» e eff
  | .UC5, _, a => ∃ eff : Occurrence, CarryTest («UC1_12.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC5» e eff
  | .EC20, _, a => ∃ eff : Occurrence, CarryTest («EC20.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC20» e eff
  | .EC21, _, a => ∃ eff : Occurrence, CarryTest («EC21.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC21» e eff
  | .EC13, _, a => ∃ eff : Occurrence, CarryTest («EC13.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC13» e eff
  | .EC13_stop, _, a => ∃ eff : Occurrence, CarryTest («UC1_2.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC13_stop» e eff
  | .EC13_start, _, a => ∃ eff : Occurrence, CarryTest («EC13_start.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC13_start» e eff
  | .EC13_low, _, a => ∃ eff : Occurrence, CarryTest («EC20.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC13_low» e eff
  | .EC13_empty, _, a => ∃ eff : Occurrence, CarryTest («EC21.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC13_empty» e eff
  | .EC13_after_stop, _, a => ∃ eff : Occurrence, CarryTest («EC13.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC13_after_stop» e eff
  | .EC13_halt, _, a => ∃ eff : Occurrence, CarryTest («EC13_halt.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC13_halt» e eff
  | .EC20_stop, _, a => ∃ eff : Occurrence, CarryTest («UC1_2.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC20_stop» e eff
  | .EC20_start, _, a => ∃ eff : Occurrence, CarryTest («EC13_start.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC20_start» e eff
  | .EC20_empty, _, a => ∃ eff : Occurrence, CarryTest («EC21.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC20_empty» e eff
  | .EC20_halt, _, a => ∃ eff : Occurrence, CarryTest («EC13_halt.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:EC20_halt» e eff
  | .KVO, _, a => ∃ eff : Occurrence, CarryTest («KVO.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:KVO» e eff
  | .KVO_stop, _, a => ∃ eff : Occurrence, CarryTest («UC1_2.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:KVO_stop» e eff
  | .KVO_start, _, a => ∃ eff : Occurrence, CarryTest («EC13_start.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:KVO_start» e eff
  | .KVO_low, _, a => ∃ eff : Occurrence, CarryTest («EC20.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:KVO_low» e eff
  | .KVO_empty, _, a => ∃ eff : Occurrence, CarryTest («EC21.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:KVO_empty» e eff
  | .KVO_halt, _, a => ∃ eff : Occurrence, CarryTest («EC13_halt.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:KVO_halt» e eff
  | .KVO_after_stop, _, a => ∃ eff : Occurrence, CarryTest («KVO.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:KVO_after_stop» e eff
  | .Halt, _, a => ∃ eff : Occurrence, CarryTest («EC13_halt.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:Halt» e eff
  | .Halt_after_stop, _, a => ∃ eff : Occurrence, CarryTest («EC13_halt.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:Halt_after_stop» e eff
  | .UC1_17a, _, a => ∃ eff : Occurrence, CarryTest («UC1_2.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_17a» e eff
  | .UC1_17, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_17» e eff
  | .UC1_18, _, a => ∃ eff : Occurrence, CarryTest («UC1_2.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_18» e eff
  | .UC8_4, _, a => ∃ eff : Occurrence, CarryTest («UC8_4.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC8_4» e eff
  | .UC8_5, _, a => ∃ eff : Occurrence, CarryTest («UC1_2.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC8_5» e eff
  | .UC1_19, _, a => ∃ eff : Occurrence, CarryTest («UC1_2.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_19» e eff
  | .UC1_19a, _, a => ∃ eff : Occurrence, CarryTest («UC1_19a.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:UC1_19a» e eff

/-- Boss_Thread.i's state machine as `PO.Machine` sees it. -/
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

open BT_2.Boss_Thread.i in
theorem vc_transition (e : Env) (τ : Trans) (o a : Occurrence) (hp : performs e τ o a) :
    Triple ((machine e).pre τ o) a (assertion e (target τ)) := by
  cases τ
  · -- UC1_1:  UC1_1_press_power_switch -> EC4_POST
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_1 o t → (fun _ => True) t := fun t h => h.2
    exact fun hP => he ▸ «tri:UC1_1» e eff hs (hc (hpre _ hP))
  · -- EC4:  EC4_POST -> EC4_POST_fail
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC4 o t → («EC4.1/Q» e) t := fun t h => («EC4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC4» e eff hs (hc (hpre _ hP))
  · -- EC4a:  EC4_POST_fail -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC4a o t → («UC1_1.3/W» e) t := fun t h => («EC4a.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC4a» e eff hs (hc (hpre _ hP))
  · -- EC4b:  EC4_POST -> UC1_2_make_sound
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC4b o t → («EC4b.1/Q» e) t := fun t h => («EC4b.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC4b» e eff hs (hc (hpre _ hP))
  · -- UC1_2:  UC1_2_make_sound -> UC1_3_display_scan_badge
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_2 o t → («UC1_2.1/Q» e) t := fun t h => («UC1_2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:UC1_2» e eff hs (hc (hpre _ hP))
  · -- EC17:  UC1_2_make_sound -> EC17_audio_fail
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC17 o t → («EC17.1/W» e) t := fun t h => («EC17.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC17» e eff hs (hc (hpre _ hP))
  · -- EC17a_stop_button_pressed:  EC17_audio_fail -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC17a_stop_button_pressed o t → («UC1_2.1/Q» e) t := fun t h => («EC17a_stop_button_pressed.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC17a_stop_button_pressed» e eff hs (hc (hpre _ hP))
  · -- EC17a_timeout:  EC17_audio_fail -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC17a_timeout o t → («EC4a.3/W» e) t := fun t h => («EC17a_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC17a_timeout» e eff hs (hc (hpre _ hP))
  · -- UC1_3:  UC1_3_display_scan_badge -> UC1_3_do_scan
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_3 o t → (fun _ => True) t := fun t h => h.2
    exact fun hP => he ▸ «tri:UC1_3» e eff hs (hc (hpre _ hP))
  · -- UC1_3a:  UC1_3_do_scan -> UC1_4_authenticate_clinician
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_3a o t → («UC1_3a.1/Q» e) t := fun t h => («UC1_3a.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:UC1_3a» e eff hs (hc (hpre _ hP))
  · -- UC1_3_rescan:  UC1_3_do_scan -> UC1_3_do_scan
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_3_rescan o t → («UC1_3_rescan.1/W» e) t := fun t h => («UC1_3_rescan.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:UC1_3_rescan» e eff hs (hc (hpre _ hP))
  · -- UC1_4:  UC1_4_authenticate_clinician -> UC1_5_display_scan_wristband
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_4 o t → («UC1_4.1/Q» e) t := fun t h => («UC1_4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:UC1_4» e eff hs (hc (hpre _ hP))
  · -- EC14:  UC1_4_authenticate_clinician -> EC14_clinician_authentication_fail
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC14 o t → («EC14.1/Q» e) t := fun t h => («EC14.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC14» e eff hs (hc (hpre _ hP))
  · -- EC14a_stop_button_pressed:  EC14_clinician_authentication_fail -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC14a_stop_button_pressed o t → («UC1_2.1/Q» e) t := fun t h => («EC14a_stop_button_pressed.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC14a_stop_button_pressed» e eff hs (hc (hpre _ hP))
  · -- EC14a_timeout:  EC14_clinician_authentication_fail -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC14a_timeout o t → («EC4a.3/W» e) t := fun t h => («EC14a_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC14a_timeout» e eff hs (hc (hpre _ hP))
  · -- UC1_5:  UC1_5_display_scan_wristband -> UC1_6_authenticate_patient
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_5 o t → («UC1_3a.1/Q» e) t := fun t h => («UC1_5.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:UC1_5» e eff hs (hc (hpre _ hP))
  · -- UC1_6:  UC1_6_authenticate_patient -> UC1_7_display_scan_Rx
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_6 o t → («UC1_4.1/Q» e) t := fun t h => («UC1_6.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:UC1_6» e eff hs (hc (hpre _ hP))
  · -- EC15:  UC1_6_authenticate_patient -> EC15_patient_authentication_fail
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC15 o t → («EC14.1/Q» e) t := fun t h => («EC15.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC15» e eff hs (hc (hpre _ hP))
  · -- EC15a_stop_button_pressed:  EC15_patient_authentication_fail -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC15a_stop_button_pressed o t → («UC1_2.1/Q» e) t := fun t h => («EC15a_stop_button_pressed.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC15a_stop_button_pressed» e eff hs (hc (hpre _ hP))
  · -- EC15a_timeout:  EC15_patient_authentication_fail -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC15a_timeout o t → («EC4a.3/W» e) t := fun t h => («EC15a_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC15a_timeout» e eff hs (hc (hpre _ hP))
  · -- UC1_7:  UC1_7_display_scan_Rx -> UC1_8_authenticate_Rx
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_7 o t → («UC1_3a.1/Q» e) t := fun t h => («UC1_7.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:UC1_7» e eff hs (hc (hpre _ hP))
  · -- UC1_8:  UC1_8_authenticate_Rx -> UC1_9_drug_check
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_8 o t → («UC1_4.1/Q» e) t := fun t h => («UC1_8.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:UC1_8» e eff hs (hc (hpre _ hP))
  · -- EC16:  UC1_8_authenticate_Rx -> EC16_Rx_authentication_fail
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC16 o t → («EC14.1/Q» e) t := fun t h => («EC16.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC16» e eff hs (hc (hpre _ hP))
  · -- EC16a_stop_button_pressed:  EC16_Rx_authentication_fail -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC16a_stop_button_pressed o t → («UC1_2.1/Q» e) t := fun t h => («EC16a_stop_button_pressed.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC16a_stop_button_pressed» e eff hs (hc (hpre _ hP))
  · -- EC16a_timeout:  EC16_Rx_authentication_fail -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC16a_timeout o t → («EC4a.3/W» e) t := fun t h => («EC16a_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC16a_timeout» e eff hs (hc (hpre _ hP))
  · -- UC1_9a:  UC1_9_drug_check -> UC1_9_drug_not_in_library
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_9a o t → («UC1_9a.1/Q» e) t := fun t h => («UC1_9a.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:UC1_9a» e eff hs (hc (hpre _ hP))
  · -- UC1_9b_stop_button_pressed:  UC1_9_drug_not_in_library -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_9b_stop_button_pressed o t → («UC1_2.1/Q» e) t := fun t h => («UC1_9b_stop_button_pressed.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:UC1_9b_stop_button_pressed» e eff hs (hc (hpre _ hP))
  · -- UC1_9b_timeout:  UC1_9_drug_not_in_library -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_9b_timeout o t → («EC4a.3/W» e) t := fun t h => («UC1_9b_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:UC1_9b_timeout» e eff hs (hc (hpre _ hP))
  · -- EC3:  UC1_9_drug_check -> EC3_hard_limit_fail
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC3 o t → («EC3.1/Q» e) t := fun t h => («EC3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC3» e eff hs (hc (hpre _ hP))
  · -- EC3a_stop_button_pressed:  EC3_hard_limit_fail -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC3a_stop_button_pressed o t → («UC1_2.1/Q» e) t := fun t h => («EC3a_stop_button_pressed.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC3a_stop_button_pressed» e eff hs (hc (hpre _ hP))
  · -- EC3a_timeout:  EC3_hard_limit_fail -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC3a_timeout o t → («EC4a.3/W» e) t := fun t h => («EC3a_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC3a_timeout» e eff hs (hc (hpre _ hP))
  · -- EC2:  UC1_9_drug_check -> EC2_soft_limit_rejected
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC2 o t → («EC2.1/Q» e) t := fun t h => («EC2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC2» e eff hs (hc (hpre _ hP))
  · -- EC2a_stop_button_pressed:  EC2_soft_limit_rejected -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC2a_stop_button_pressed o t → («UC1_2.1/Q» e) t := fun t h => («EC2a_stop_button_pressed.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC2a_stop_button_pressed» e eff hs (hc (hpre _ hP))
  · -- EC2a_timeout:  EC2_soft_limit_rejected -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC2a_timeout o t → («EC4a.3/W» e) t := fun t h => («EC2a_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC2a_timeout» e eff hs (hc (hpre _ hP))
  · -- UC1_9c:  UC1_9_drug_check -> UC1_10_display_insert_vial
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_9c o t → («UC1_9c.1/Q» e) t := fun t h => («UC1_9c.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:UC1_9c» e eff hs (hc (hpre _ hP))
  · -- UC1_10:  UC1_10_display_insert_vial -> UC1_11_display_attach_tube
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_10 o t → («UC1_10.1/Q» e) t := fun t h => («UC1_10.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:UC1_10» e eff hs (hc (hpre _ hP))
  · -- UC1_11:  UC1_11_display_attach_tube -> UC1_12_display_prime_pump
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_11 o t → («UC1_11.1/W» e) t := fun t h => («UC1_11.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:UC1_11» e eff hs (hc (hpre _ hP))
  · -- UC1_12:  UC1_12_display_prime_pump -> UC1_12_prime_start
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_12 o t → («UC1_12.1/Q» e) t := fun t h => («UC1_12.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:UC1_12» e eff hs (hc (hpre _ hP))
  · -- UC1_13:  UC1_12_prime_start -> UC1_13_display_insert_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_13 o t → («UC1_13.1/Q» e) t := fun t h => («UC1_13.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:UC1_13» e eff hs (hc (hpre _ hP))
  · -- EC6:  UC1_12_prime_start -> EC6_display_priming_fail
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC6 o t → («EC6.1/W» e) t := fun t h => («EC6.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:EC6» e eff hs (hc (hpre _ hP))
  · -- EC6a_stop_button_pressed:  EC6_display_priming_fail -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC6a_stop_button_pressed o t → («UC1_2.1/Q» e) t := fun t h => («EC6a_stop_button_pressed.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC6a_stop_button_pressed» e eff hs (hc (hpre _ hP))
  · -- EC6a_timeout:  EC6_display_priming_fail -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC6a_timeout o t → («EC4a.3/W» e) t := fun t h => («EC6a_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC6a_timeout» e eff hs (hc (hpre _ hP))
  · -- UC1_15:  UC1_13_display_insert_needle -> UC1_15_continue_basal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_15 o t → («UC1_12.1/Q» e) t := fun t h => («UC1_15.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:UC1_15» e eff hs (hc (hpre _ hP))
  · -- EC24_wristband_pause:  UC1_5_display_scan_wristband -> EC24_wristband
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_wristband_pause o t → («EC24_wristband_pause.1/W» e) t := fun t h => («EC24_wristband_pause.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC24_wristband_pause» e eff hs (hc (hpre _ hP))
  · -- EC24_wristband_resume:  EC24_wristband -> UC1_5_display_scan_wristband
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_wristband_resume o t → («UC1_4.1/Q» e) t := fun t h => («EC24_wristband_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC24_wristband_resume» e eff hs (hc (hpre _ hP))
  · -- EC24_wristband_scan:  EC24_wristband -> EC24_wristband
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_wristband_scan o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:EC24_wristband_scan» e eff hs (hc (hpre _ hP))
  · -- EC24_wristband_fail:  EC24_wristband -> EC24_wristband
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_wristband_fail o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:EC24_wristband_fail» e eff hs (hc (hpre _ hP))
  · -- EC24_label_pause:  UC1_7_display_scan_Rx -> EC24_label
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_label_pause o t → («EC24_wristband_pause.1/W» e) t := fun t h => («EC24_label_pause.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC24_label_pause» e eff hs (hc (hpre _ hP))
  · -- EC24_label_resume:  EC24_label -> UC1_7_display_scan_Rx
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_label_resume o t → («UC1_4.1/Q» e) t := fun t h => («EC24_label_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC24_label_resume» e eff hs (hc (hpre _ hP))
  · -- EC24_label_scan:  EC24_label -> EC24_label
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_label_scan o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:EC24_label_scan» e eff hs (hc (hpre _ hP))
  · -- EC24_label_fail:  EC24_label -> EC24_label
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_label_fail o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:EC24_label_fail» e eff hs (hc (hpre _ hP))
  · -- EC24_check_pause:  UC1_9_drug_check -> EC24_check
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_check_pause o t → («EC24_wristband_pause.1/W» e) t := fun t h => («EC24_check_pause.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC24_check_pause» e eff hs (hc (hpre _ hP))
  · -- EC24_check_resume:  EC24_check -> UC1_9_drug_check
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_check_resume o t → («UC1_4.1/Q» e) t := fun t h => («EC24_check_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC24_check_resume» e eff hs (hc (hpre _ hP))
  · -- EC24_vial_pause:  UC1_10_display_insert_vial -> EC24_vial
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_vial_pause o t → («EC24_vial_pause.1/W» e) t := fun t h => («EC24_vial_pause.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:EC24_vial_pause» e eff hs (hc (hpre _ hP))
  · -- EC24_vial_resume:  EC24_vial -> UC1_10_display_insert_vial
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_vial_resume o t → («EC24_vial_resume.1/Q» e) t := fun t h => («EC24_vial_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:EC24_vial_resume» e eff hs (hc (hpre _ hP))
  · -- EC24_vial_door:  EC24_vial -> EC24_vial
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_vial_door o t → («UC1_10.1/Q» e) t := fun t h => («EC24_vial_door.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:EC24_vial_door» e eff hs (hc (hpre _ hP))
  · -- EC24_prime_pause:  UC1_12_display_prime_pump -> EC24_prime
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_prime_pause o t → («EC24_vial_pause.1/W» e) t := fun t h => («EC24_prime_pause.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:EC24_prime_pause» e eff hs (hc (hpre _ hP))
  · -- EC24_prime_resume:  EC24_prime -> UC1_12_display_prime_pump
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_prime_resume o t → («EC24_vial_resume.1/Q» e) t := fun t h => («EC24_prime_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:EC24_prime_resume» e eff hs (hc (hpre _ hP))
  · -- EC24_prime_start:  EC24_prime -> EC24_prime
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_prime_start o t → («UC1_12.1/Q» e) t := fun t h => («EC24_prime_start.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:EC24_prime_start» e eff hs (hc (hpre _ hP))
  · -- EC24_needle_pause:  UC1_13_display_insert_needle -> EC24_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_needle_pause o t → («EC24_vial_pause.1/W» e) t := fun t h => («EC24_needle_pause.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:EC24_needle_pause» e eff hs (hc (hpre _ hP))
  · -- EC24_needle_resume:  EC24_needle -> UC1_13_display_insert_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_needle_resume o t → («EC24_vial_resume.1/Q» e) t := fun t h => («EC24_needle_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:EC24_needle_resume» e eff hs (hc (hpre _ hP))
  · -- EC24_needle_start:  EC24_needle -> EC24_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_needle_start o t → («UC1_12.1/Q» e) t := fun t h => («EC24_needle_start.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:EC24_needle_start» e eff hs (hc (hpre _ hP))
  · -- EC24_check_okay:  EC24_check -> EC24_vial
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC24_check_okay o t → («UC1_9c.1/Q» e) t := fun t h => («EC24_check_okay.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC24_check_okay» e eff hs (hc (hpre _ hP))
  · -- UC1_16:  UC1_15_continue_basal -> UC1_16_stop_button_pressed
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_16 o t → («UC1_13.1/Q» e) t := fun t h => («UC1_16.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:UC1_16» e eff hs (hc (hpre _ hP))
  · -- UC7:  UC1_16_stop_button_pressed -> UC1_15_continue_basal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC7 o t → («UC1_12.1/Q» e) t := fun t h => («UC7.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:UC7» e eff hs (hc (hpre _ hP))
  · -- UC5:  UC1_15_continue_basal -> UC1_15_continue_basal
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC5 o t → («UC1_12.1/Q» e) t := fun t h => («UC5.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:UC5» e eff hs (hc (hpre _ hP))
  · -- EC20:  UC1_15_continue_basal -> EC20_KVO_until_stop
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC20 o t → («EC20.1/Q» e) t := fun t h => («EC20.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:EC20» e eff hs (hc (hpre _ hP))
  · -- EC21:  UC1_15_continue_basal -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC21 o t → («EC21.1/Q» e) t := fun t h => («EC21.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:EC21» e eff hs (hc (hpre _ hP))
  · -- EC13:  UC1_15_continue_basal -> EC13_KVO_until_stop
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC13 o t → («EC13.1/Q» e) t := fun t h => («EC13.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:EC13» e eff hs (hc (hpre _ hP))
  · -- EC13_stop:  EC13_KVO_until_stop -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC13_stop o t → («UC1_2.1/Q» e) t := fun t h => («EC13_stop.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC13_stop» e eff hs (hc (hpre _ hP))
  · -- EC13_start:  EC13_KVO_until_stop -> EC13_KVO_until_stop
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC13_start o t → («EC13_start.1/Q» e) t := fun t h => («EC13_start.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC13_start» e eff hs (hc (hpre _ hP))
  · -- EC13_low:  EC13_KVO_until_stop -> EC13_KVO_until_stop
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC13_low o t → («EC20.1/Q» e) t := fun t h => («EC13_low.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC13_low» e eff hs (hc (hpre _ hP))
  · -- EC13_empty:  EC13_KVO_until_stop -> EC13_KVO_until_stop
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC13_empty o t → («EC21.1/Q» e) t := fun t h => («EC13_empty.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC13_empty» e eff hs (hc (hpre _ hP))
  · -- EC13_after_stop:  UC1_16_stop_button_pressed -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC13_after_stop o t → («EC13.1/Q» e) t := fun t h => («EC13_after_stop.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:EC13_after_stop» e eff hs (hc (hpre _ hP))
  · -- EC13_halt:  EC13_KVO_until_stop -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC13_halt o t → («EC13_halt.1/Q» e) t := fun t h => («EC13_halt.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC13_halt» e eff hs (hc (hpre _ hP))
  · -- EC20_stop:  EC20_KVO_until_stop -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC20_stop o t → («UC1_2.1/Q» e) t := fun t h => («EC20_stop.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC20_stop» e eff hs (hc (hpre _ hP))
  · -- EC20_start:  EC20_KVO_until_stop -> EC20_KVO_until_stop
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC20_start o t → («EC13_start.1/Q» e) t := fun t h => («EC20_start.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC20_start» e eff hs (hc (hpre _ hP))
  · -- EC20_empty:  EC20_KVO_until_stop -> EC20_KVO_until_stop
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC20_empty o t → («EC21.1/Q» e) t := fun t h => («EC20_empty.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC20_empty» e eff hs (hc (hpre _ hP))
  · -- EC20_halt:  EC20_KVO_until_stop -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.EC20_halt o t → («EC13_halt.1/Q» e) t := fun t h => («EC20_halt.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:EC20_halt» e eff hs (hc (hpre _ hP))
  · -- KVO:  UC1_15_continue_basal -> KVO_until_stop
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.KVO o t → («KVO.1/Q» e) t := fun t h => («KVO.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:KVO» e eff hs (hc (hpre _ hP))
  · -- KVO_stop:  KVO_until_stop -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.KVO_stop o t → («UC1_2.1/Q» e) t := fun t h => («KVO_stop.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:KVO_stop» e eff hs (hc (hpre _ hP))
  · -- KVO_start:  KVO_until_stop -> KVO_until_stop
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.KVO_start o t → («EC13_start.1/Q» e) t := fun t h => («KVO_start.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:KVO_start» e eff hs (hc (hpre _ hP))
  · -- KVO_low:  KVO_until_stop -> KVO_until_stop
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.KVO_low o t → («EC20.1/Q» e) t := fun t h => («KVO_low.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:KVO_low» e eff hs (hc (hpre _ hP))
  · -- KVO_empty:  KVO_until_stop -> KVO_until_stop
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.KVO_empty o t → («EC21.1/Q» e) t := fun t h => («KVO_empty.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:KVO_empty» e eff hs (hc (hpre _ hP))
  · -- KVO_halt:  KVO_until_stop -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.KVO_halt o t → («EC13_halt.1/Q» e) t := fun t h => («KVO_halt.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:KVO_halt» e eff hs (hc (hpre _ hP))
  · -- KVO_after_stop:  UC1_16_stop_button_pressed -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.KVO_after_stop o t → («KVO.1/Q» e) t := fun t h => («KVO_after_stop.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:KVO_after_stop» e eff hs (hc (hpre _ hP))
  · -- Halt:  UC1_15_continue_basal -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.Halt o t → («EC13_halt.1/Q» e) t := fun t h => («Halt.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:Halt» e eff hs (hc (hpre _ hP))
  · -- Halt_after_stop:  UC1_16_stop_button_pressed -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.Halt_after_stop o t → («EC13_halt.1/Q» e) t := fun t h => («Halt_after_stop.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:Halt_after_stop» e eff hs (hc (hpre _ hP))
  · -- UC1_17a:  UC1_16_stop_button_pressed -> UC1_17_display_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_17a o t → («UC1_2.1/Q» e) t := fun t h => («UC1_17a.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:UC1_17a» e eff hs (hc (hpre _ hP))
  · -- UC1_17:  UC1_17_display_remove_needle -> UC1_17_remove_needle
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_17 o t → (fun _ => True) t := fun t h => h.2
    exact fun hP => he ▸ «tri:UC1_17» e eff hs (hc (hpre _ hP))
  · -- UC1_18:  UC1_17_remove_needle -> UC8_2_display_replace_vial
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_18 o t → («UC1_2.1/Q» e) t := fun t h => («UC1_18.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:UC1_18» e eff hs (hc (hpre _ hP))
  · -- UC8_4:  UC8_2_display_replace_vial -> UC8_5_flushing
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC8_4 o t → («UC8_4.1/Q» e) t := fun t h => («UC8_4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:UC8_4» e eff hs (hc (hpre _ hP))
  · -- UC8_5:  UC8_5_flushing -> UC1_18_display_remove_vial
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC8_5 o t → («UC1_2.1/Q» e) t := fun t h => («UC8_5.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:UC8_5» e eff hs (hc (hpre _ hP))
  · -- UC1_19:  UC1_18_display_remove_vial -> UC1_19_display_turn_off_pump
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_19 o t → («UC1_2.1/Q» e) t := fun t h => («UC1_19.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:UC1_19» e eff hs (hc (hpre _ hP))
  · -- UC1_19a:  UC1_19_display_turn_off_pump -> Power_Down
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.UC1_19a o t → («UC1_19a.1/Q» e) t := fun t h => («UC1_19a.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:UC1_19a» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Boss_Thread.i's verification conditions hold. -/
theorem vcs (e : Env) : VCs (machine e) where
  transition τ o a hp := vc_transition e τ o a hp
  invariant s hs t hM := by
    cases s
    · exact hs.elim
    · trivial
    · trivial
    · exact hs.elim
    · trivial
    · exact hs.elim
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · exact hs.elim
  serban s hs t hM := by
    cases s
    · exact ⟨.UC1_1, rfl, fun _ => trivial⟩
    · exact hs.elim
    · exact hs.elim
    · exact ⟨.UC1_17, rfl, fun _ => trivial⟩
    · exact hs.elim
    · exact ⟨.UC1_3, rfl, fun _ => trivial⟩
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim

/-- **Boss_Thread.i is correct.**  Every run of its state machine (`PO.Run`) that starts in `UC1_1_press_power_switch`
with its assertion true is correct (`PO.Correct`). -/
theorem BT_correct (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0))) :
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

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_1` is taken, its send `UC1_1.2` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:UC1_1.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_1) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_1 (r.stateOcc i) t → (fun _ => True) t := fun t h => h.2
  exact «out:UC1_1.2@UC1_1» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_1` is taken, its send `UC1_1.4` via `sound_type` is performed, (`sound_type` has no guaranty). -/
theorem «sends:UC1_1.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_1) :
    ∃ snd : Occurrence, Occurs e.sound_type (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_1 (r.stateOcc i) t → (fun _ => True) t := fun t h => h.2
  exact «out:UC1_1.4@UC1_1» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_1` is taken, its send `UC1_1.8` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_1.8» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_1) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_1 (r.stateOcc i) t → (fun _ => True) t := fun t h => h.2
  exact «out:UC1_1.8@UC1_1» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC4` is taken, its send `EC4.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:EC4.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC4) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC4 (r.stateOcc i) t → («EC4.1/Q» e) t := fun t h => («EC4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC4.3@EC4» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC4` is taken, its send `EC4.5` via `sound_type` is performed, (`sound_type` has no guaranty). -/
theorem «sends:EC4.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC4) :
    ∃ snd : Occurrence, Occurs e.sound_type (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC4 (r.stateOcc i) t → («EC4.1/Q» e) t := fun t h => («EC4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC4.5@EC4» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC4` is taken, its send `EC4.7` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC4.7» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC4) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC4 (r.stateOcc i) t → («EC4.1/Q» e) t := fun t h => («EC4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC4.7@EC4» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC4a` is taken, its send `EC4a.2` via `sound_type` is performed, (`sound_type` has no guaranty). -/
theorem «sends:EC4a.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC4a) :
    ∃ snd : Occurrence, Occurs e.sound_type (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC4a (r.stateOcc i) t → («UC1_1.3/W» e) t := fun t h => («EC4a.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC4a.2@EC4a» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC4a` is taken, its send `EC4a.4` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC4a.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC4a) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC4a (r.stateOcc i) t → («UC1_1.3/W» e) t := fun t h => («EC4a.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC4a.4@EC4a» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC4b` is taken, its send `EC4b.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:EC4b.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC4b) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC4b (r.stateOcc i) t → («EC4b.1/Q» e) t := fun t h => («EC4b.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC4b.3@EC4b» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC4b` is taken, its send `EC4b.5` via `sound_type` is performed, (`sound_type` has no guaranty). -/
theorem «sends:EC4b.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC4b) :
    ∃ snd : Occurrence, Occurs e.sound_type (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC4b (r.stateOcc i) t → («EC4b.1/Q» e) t := fun t h => («EC4b.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC4b.5@EC4b» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC4b` is taken, its send `EC4b.7` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC4b.7» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC4b) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC4b (r.stateOcc i) t → («EC4b.1/Q» e) t := fun t h => («EC4b.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC4b.7@EC4b» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_2` is taken, its send `UC1_2.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_2.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_2) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_2 (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («UC1_2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_2.3@UC1_2» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC17` is taken, its send `EC17.2` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:EC17.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC17) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC17 (r.stateOcc i) t → («EC17.1/W» e) t := fun t h => («EC17.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC17.2@EC17» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC17` is taken, its send `EC17.4` via `sound_type` is performed, (`sound_type` has no guaranty). -/
theorem «sends:EC17.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC17) :
    ∃ snd : Occurrence, Occurs e.sound_type (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC17 (r.stateOcc i) t → («EC17.1/W» e) t := fun t h => («EC17.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC17.4@EC17» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC17` is taken, its send `EC17.6` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC17.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC17) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC17 (r.stateOcc i) t → («EC17.1/W» e) t := fun t h => («EC17.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC17.6@EC17» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC17a_stop_button_pressed` is taken, its send `EC17a_stop_button_pressed.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC17a_stop_button_pressed.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC17a_stop_button_pressed) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC17a_stop_button_pressed (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («EC17a_stop_button_pressed.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC17a_stop_button_pressed.3@EC17a_stop_button_pressed» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC17a_timeout` is taken, its send `EC17a_timeout.2` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC17a_timeout.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC17a_timeout) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC17a_timeout (r.stateOcc i) t → («EC4a.3/W» e) t := fun t h => («EC17a_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC17a_timeout.2@EC17a_timeout» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_3` is taken, its send `UC1_3.2` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:UC1_3.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_3) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_3 (r.stateOcc i) t → (fun _ => True) t := fun t h => h.2
  exact «out:UC1_3.2@UC1_3» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_3` is taken, its send `UC1_3.3` via `do_scan` is performed, (`do_scan` has no guaranty). -/
theorem «sends:UC1_3.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_3) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_3 (r.stateOcc i) t → (fun _ => True) t := fun t h => h.2
  exact «out:UC1_3.3@UC1_3» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_3a` is taken, its send `UC1_3a.2` via `authenticate_clinician` is performed, (`authenticate_clinician` has no guaranty). -/
theorem «sends:UC1_3a.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_3a) :
    ∃ snd : Occurrence, Occurs e.authenticate_clinician (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_3a (r.stateOcc i) t → («UC1_3a.1/Q» e) t := fun t h => («UC1_3a.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_3a.2@UC1_3a» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_3a` is taken, its send `UC1_3a.4` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_3a.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_3a) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_3a (r.stateOcc i) t → («UC1_3a.1/Q» e) t := fun t h => («UC1_3a.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_3a.4@UC1_3a» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_3_rescan` is taken, its send `UC1_3_rescan.2` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:UC1_3_rescan.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_3_rescan) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_3_rescan (r.stateOcc i) t → («UC1_3_rescan.1/W» e) t := fun t h => («UC1_3_rescan.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_3_rescan.2@UC1_3_rescan» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_3_rescan` is taken, its send `UC1_3_rescan.3` via `do_scan` is performed, (`do_scan` has no guaranty). -/
theorem «sends:UC1_3_rescan.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_3_rescan) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_3_rescan (r.stateOcc i) t → («UC1_3_rescan.1/W» e) t := fun t h => («UC1_3_rescan.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_3_rescan.3@UC1_3_rescan» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_4` is taken, its send `UC1_4.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:UC1_4.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_4) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_4 (r.stateOcc i) t → («UC1_4.1/Q» e) t := fun t h => («UC1_4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_4.3@UC1_4» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_4` is taken, its send `UC1_4.4` via `do_scan` is performed, (`do_scan` has no guaranty). -/
theorem «sends:UC1_4.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_4) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_4 (r.stateOcc i) t → («UC1_4.1/Q» e) t := fun t h => («UC1_4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_4.4@UC1_4» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_4` is taken, its send `UC1_4.6` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_4.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_4) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_4 (r.stateOcc i) t → («UC1_4.1/Q» e) t := fun t h => («UC1_4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_4.6@UC1_4» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC14` is taken, its send `EC14.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:EC14.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC14) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC14 (r.stateOcc i) t → («EC14.1/Q» e) t := fun t h => («EC14.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC14.3@EC14» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC14` is taken, its send `EC14.5` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC14.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC14) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC14 (r.stateOcc i) t → («EC14.1/Q» e) t := fun t h => («EC14.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC14.5@EC14» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC14a_stop_button_pressed` is taken, its send `EC14a_stop_button_pressed.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC14a_stop_button_pressed.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC14a_stop_button_pressed) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC14a_stop_button_pressed (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («EC14a_stop_button_pressed.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC14a_stop_button_pressed.3@EC14a_stop_button_pressed» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC14a_timeout` is taken, its send `EC14a_timeout.2` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC14a_timeout.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC14a_timeout) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC14a_timeout (r.stateOcc i) t → («EC4a.3/W» e) t := fun t h => («EC14a_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC14a_timeout.2@EC14a_timeout» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_5` is taken, its send `UC1_5.2` via `authenticate_patient` is performed, (`authenticate_patient` has no guaranty). -/
theorem «sends:UC1_5.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_5) :
    ∃ snd : Occurrence, Occurs e.authenticate_patient (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_5 (r.stateOcc i) t → («UC1_3a.1/Q» e) t := fun t h => («UC1_5.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_5.2@UC1_5» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_5` is taken, its send `UC1_5.4` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_5.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_5) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_5 (r.stateOcc i) t → («UC1_3a.1/Q» e) t := fun t h => («UC1_5.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_5.4@UC1_5» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_6` is taken, its send `UC1_6.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:UC1_6.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_6) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_6 (r.stateOcc i) t → («UC1_4.1/Q» e) t := fun t h => («UC1_6.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_6.3@UC1_6» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_6` is taken, its send `UC1_6.4` via `do_scan` is performed, (`do_scan` has no guaranty). -/
theorem «sends:UC1_6.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_6) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_6 (r.stateOcc i) t → («UC1_4.1/Q» e) t := fun t h => («UC1_6.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_6.4@UC1_6» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_6` is taken, its send `UC1_6.6` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_6.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_6) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_6 (r.stateOcc i) t → («UC1_4.1/Q» e) t := fun t h => («UC1_6.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_6.6@UC1_6» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC15` is taken, its send `EC15.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:EC15.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC15) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC15 (r.stateOcc i) t → («EC14.1/Q» e) t := fun t h => («EC15.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC15.3@EC15» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC15` is taken, its send `EC15.5` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC15.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC15) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC15 (r.stateOcc i) t → («EC14.1/Q» e) t := fun t h => («EC15.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC15.5@EC15» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC15a_stop_button_pressed` is taken, its send `EC15a_stop_button_pressed.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC15a_stop_button_pressed.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC15a_stop_button_pressed) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC15a_stop_button_pressed (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («EC15a_stop_button_pressed.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC15a_stop_button_pressed.3@EC15a_stop_button_pressed» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC15a_timeout` is taken, its send `EC15a_timeout.2` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC15a_timeout.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC15a_timeout) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC15a_timeout (r.stateOcc i) t → («EC4a.3/W» e) t := fun t h => («EC15a_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC15a_timeout.2@EC15a_timeout» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_7` is taken, its send `UC1_7.2` via `authenticate_prescription` is performed, (`authenticate_prescription` has no guaranty). -/
theorem «sends:UC1_7.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_7) :
    ∃ snd : Occurrence, Occurs e.authenticate_prescription (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_7 (r.stateOcc i) t → («UC1_3a.1/Q» e) t := fun t h => («UC1_7.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_7.2@UC1_7» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_7` is taken, its send `UC1_7.4` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_7.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_7) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_7 (r.stateOcc i) t → («UC1_3a.1/Q» e) t := fun t h => («UC1_7.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_7.4@UC1_7» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_8` is taken, its send `UC1_8.2` via `check_prescription` is performed, (`check_prescription` has no guaranty). -/
theorem «sends:UC1_8.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_8) :
    ∃ snd : Occurrence, Occurs e.check_prescription (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_8 (r.stateOcc i) t → («UC1_4.1/Q» e) t := fun t h => («UC1_8.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_8.2@UC1_8» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_8` is taken, its send `UC1_8.4` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_8.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_8) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_8 (r.stateOcc i) t → («UC1_4.1/Q» e) t := fun t h => («UC1_8.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_8.4@UC1_8» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC16` is taken, its send `EC16.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:EC16.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC16) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC16 (r.stateOcc i) t → («EC14.1/Q» e) t := fun t h => («EC16.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC16.3@EC16» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC16` is taken, its send `EC16.5` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC16.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC16) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC16 (r.stateOcc i) t → («EC14.1/Q» e) t := fun t h => («EC16.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC16.5@EC16» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC16a_stop_button_pressed` is taken, its send `EC16a_stop_button_pressed.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC16a_stop_button_pressed.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC16a_stop_button_pressed) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC16a_stop_button_pressed (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («EC16a_stop_button_pressed.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC16a_stop_button_pressed.3@EC16a_stop_button_pressed» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC16a_timeout` is taken, its send `EC16a_timeout.2` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC16a_timeout.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC16a_timeout) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC16a_timeout (r.stateOcc i) t → («EC4a.3/W» e) t := fun t h => («EC16a_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC16a_timeout.2@EC16a_timeout» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_9a` is taken, its send `UC1_9a.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:UC1_9a.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_9a) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_9a (r.stateOcc i) t → («UC1_9a.1/Q» e) t := fun t h => («UC1_9a.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_9a.3@UC1_9a» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_9a` is taken, its send `UC1_9a.5` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_9a.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_9a) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_9a (r.stateOcc i) t → («UC1_9a.1/Q» e) t := fun t h => («UC1_9a.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_9a.5@UC1_9a» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_9b_stop_button_pressed` is taken, its send `UC1_9b_stop_button_pressed.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_9b_stop_button_pressed.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_9b_stop_button_pressed) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_9b_stop_button_pressed (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («UC1_9b_stop_button_pressed.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_9b_stop_button_pressed.3@UC1_9b_stop_button_pressed» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_9b_timeout` is taken, its send `UC1_9b_timeout.2` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_9b_timeout.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_9b_timeout) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_9b_timeout (r.stateOcc i) t → («EC4a.3/W» e) t := fun t h => («UC1_9b_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_9b_timeout.2@UC1_9b_timeout» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC3` is taken, its send `EC3.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:EC3.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC3) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC3 (r.stateOcc i) t → («EC3.1/Q» e) t := fun t h => («EC3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC3.3@EC3» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC3` is taken, its send `EC3.5` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC3.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC3) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC3 (r.stateOcc i) t → («EC3.1/Q» e) t := fun t h => («EC3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC3.5@EC3» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC3a_stop_button_pressed` is taken, its send `EC3a_stop_button_pressed.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC3a_stop_button_pressed.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC3a_stop_button_pressed) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC3a_stop_button_pressed (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («EC3a_stop_button_pressed.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC3a_stop_button_pressed.3@EC3a_stop_button_pressed» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC3a_timeout` is taken, its send `EC3a_timeout.2` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC3a_timeout.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC3a_timeout) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC3a_timeout (r.stateOcc i) t → («EC4a.3/W» e) t := fun t h => («EC3a_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC3a_timeout.2@EC3a_timeout» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC2` is taken, its send `EC2.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:EC2.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC2) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC2 (r.stateOcc i) t → («EC2.1/Q» e) t := fun t h => («EC2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC2.3@EC2» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC2` is taken, its send `EC2.5` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC2.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC2) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC2 (r.stateOcc i) t → («EC2.1/Q» e) t := fun t h => («EC2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC2.5@EC2» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC2a_stop_button_pressed` is taken, its send `EC2a_stop_button_pressed.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC2a_stop_button_pressed.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC2a_stop_button_pressed) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC2a_stop_button_pressed (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («EC2a_stop_button_pressed.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC2a_stop_button_pressed.3@EC2a_stop_button_pressed» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC2a_timeout` is taken, its send `EC2a_timeout.2` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC2a_timeout.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC2a_timeout) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC2a_timeout (r.stateOcc i) t → («EC4a.3/W» e) t := fun t h => («EC2a_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC2a_timeout.2@EC2a_timeout» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_9c` is taken, its send `UC1_9c.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:UC1_9c.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_9c) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_9c (r.stateOcc i) t → («UC1_9c.1/Q» e) t := fun t h => («UC1_9c.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_9c.3@UC1_9c» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_9c` is taken, its send `UC1_9c.4` via `begin_infusion` is performed, with `begin_infusion`'s guaranty true when it starts. -/
theorem «sends:UC1_9c.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_9c) :
    ∃ snd : Occurrence, Occurs e.begin_infusion (effectiveEnd snd) ∧ (M_UC1_10_display_insert_vial e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_9c (r.stateOcc i) t → («UC1_9c.1/Q» e) t := fun t h => («UC1_9c.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_9c.4@UC1_9c» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_9c` is taken, its send `UC1_9c.6` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_9c.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_9c) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_9c (r.stateOcc i) t → («UC1_9c.1/Q» e) t := fun t h => («UC1_9c.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_9c.6@UC1_9c» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_10` is taken, its send `UC1_10.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:UC1_10.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_10) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_10 (r.stateOcc i) t → («UC1_10.1/Q» e) t := fun t h => («UC1_10.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC1_10.3@UC1_10» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_10` is taken, its send `UC1_10.7` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_10.7» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_10) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_10 (r.stateOcc i) t → («UC1_10.1/Q» e) t := fun t h => («UC1_10.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC1_10.7@UC1_10» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_11` is taken, its send `UC1_11.2` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:UC1_11.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_11) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_11 (r.stateOcc i) t → («UC1_11.1/W» e) t := fun t h => («UC1_11.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC1_11.2@UC1_11» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_11` is taken, its send `UC1_11.4` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_11.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_11) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_11 (r.stateOcc i) t → («UC1_11.1/W» e) t := fun t h => («UC1_11.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC1_11.4@UC1_11» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_12` is taken, its send `UC1_12.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:UC1_12.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_12) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_12 (r.stateOcc i) t → («UC1_12.1/Q» e) t := fun t h => («UC1_12.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC1_12.3@UC1_12» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_12` is taken, its send `UC1_12.4` via `begin_priming` is performed, (`begin_priming` has no guaranty). -/
theorem «sends:UC1_12.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_12) :
    ∃ snd : Occurrence, Occurs e.begin_priming (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_12 (r.stateOcc i) t → («UC1_12.1/Q» e) t := fun t h => («UC1_12.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC1_12.4@UC1_12» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_12` is taken, its send `UC1_12.6` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_12.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_12) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_12 (r.stateOcc i) t → («UC1_12.1/Q» e) t := fun t h => («UC1_12.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC1_12.6@UC1_12» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_13` is taken, its send `UC1_13.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:UC1_13.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_13) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_13 (r.stateOcc i) t → («UC1_13.1/Q» e) t := fun t h => («UC1_13.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC1_13.3@UC1_13» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_13` is taken, its send `UC1_13.4` via `end_priming` is performed, (`end_priming` has no guaranty). -/
theorem «sends:UC1_13.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_13) :
    ∃ snd : Occurrence, Occurs e.end_priming (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_13 (r.stateOcc i) t → («UC1_13.1/Q» e) t := fun t h => («UC1_13.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC1_13.4@UC1_13» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_13` is taken, its send `UC1_13.6` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_13.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_13) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_13 (r.stateOcc i) t → («UC1_13.1/Q» e) t := fun t h => («UC1_13.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC1_13.6@UC1_13» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC6` is taken, its send `EC6.2` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:EC6.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC6) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC6 (r.stateOcc i) t → («EC6.1/W» e) t := fun t h => («EC6.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC6.2@EC6» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC6` is taken, its send `EC6.3` via `end_priming` is performed, (`end_priming` has no guaranty). -/
theorem «sends:EC6.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC6) :
    ∃ snd : Occurrence, Occurs e.end_priming (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC6 (r.stateOcc i) t → («EC6.1/W» e) t := fun t h => («EC6.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC6.3@EC6» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC6` is taken, its send `EC6.4` via `priming_failure` is performed, with `priming_failure`'s guaranty true when it starts. -/
theorem «sends:EC6.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC6) :
    ∃ snd : Occurrence, Occurs e.priming_failure (effectiveEnd snd) ∧ («priming_failure/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC6 (r.stateOcc i) t → («EC6.1/W» e) t := fun t h => («EC6.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC6.4@EC6» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC6` is taken, its send `EC6.6` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC6.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC6) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC6 (r.stateOcc i) t → («EC6.1/W» e) t := fun t h => («EC6.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC6.6@EC6» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC6a_stop_button_pressed` is taken, its send `EC6a_stop_button_pressed.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC6a_stop_button_pressed.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC6a_stop_button_pressed) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC6a_stop_button_pressed (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («EC6a_stop_button_pressed.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC6a_stop_button_pressed.3@EC6a_stop_button_pressed» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC6a_timeout` is taken, its send `EC6a_timeout.2` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC6a_timeout.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC6a_timeout) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC6a_timeout (r.stateOcc i) t → («EC4a.3/W» e) t := fun t h => («EC6a_timeout.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC6a_timeout.2@EC6a_timeout» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_15` is taken, its send `UC1_15.2` via `begin_infusion` is performed, with `begin_infusion`'s guaranty true when it starts. -/
theorem «sends:UC1_15.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_15) :
    ∃ snd : Occurrence, Occurs e.begin_infusion (effectiveEnd snd) ∧ (M_UC1_10_display_insert_vial e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_15 (r.stateOcc i) t → («UC1_12.1/Q» e) t := fun t h => («UC1_15.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC1_15.2@UC1_15» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_15` is taken, its send `UC1_15.4` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_15.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_15) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_15 (r.stateOcc i) t → («UC1_12.1/Q» e) t := fun t h => («UC1_15.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC1_15.4@UC1_15» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_wristband_pause` is taken, its send `EC24_wristband_pause.2` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC24_wristband_pause.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_wristband_pause) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_wristband_pause (r.stateOcc i) t → («EC24_wristband_pause.1/W» e) t := fun t h => («EC24_wristband_pause.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC24_wristband_pause.2@EC24_wristband_pause» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_wristband_pause` is taken, its send `EC24_wristband_pause.3` via `long_pause` is performed, with `long_pause`'s guaranty true when it starts. -/
theorem «sends:EC24_wristband_pause.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_wristband_pause) :
    ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧ («long_pause/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_wristband_pause (r.stateOcc i) t → («EC24_wristband_pause.1/W» e) t := fun t h => («EC24_wristband_pause.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC24_wristband_pause.3@EC24_wristband_pause» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_wristband_resume` is taken, its send `EC24_wristband_resume.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:EC24_wristband_resume.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_wristband_resume) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_wristband_resume (r.stateOcc i) t → («UC1_4.1/Q» e) t := fun t h => («EC24_wristband_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC24_wristband_resume.3@EC24_wristband_resume» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_wristband_resume` is taken, its send `EC24_wristband_resume.4` via `do_scan` is performed, (`do_scan` has no guaranty). -/
theorem «sends:EC24_wristband_resume.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_wristband_resume) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_wristband_resume (r.stateOcc i) t → («UC1_4.1/Q» e) t := fun t h => («EC24_wristband_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC24_wristband_resume.4@EC24_wristband_resume» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_wristband_resume` is taken, its send `EC24_wristband_resume.6` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC24_wristband_resume.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_wristband_resume) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_wristband_resume (r.stateOcc i) t → («UC1_4.1/Q» e) t := fun t h => («EC24_wristband_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC24_wristband_resume.6@EC24_wristband_resume» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_label_pause` is taken, its send `EC24_label_pause.2` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC24_label_pause.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_label_pause) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_label_pause (r.stateOcc i) t → («EC24_wristband_pause.1/W» e) t := fun t h => («EC24_label_pause.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC24_label_pause.2@EC24_label_pause» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_label_pause` is taken, its send `EC24_label_pause.3` via `long_pause` is performed, with `long_pause`'s guaranty true when it starts. -/
theorem «sends:EC24_label_pause.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_label_pause) :
    ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧ («long_pause/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_label_pause (r.stateOcc i) t → («EC24_wristband_pause.1/W» e) t := fun t h => («EC24_label_pause.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC24_label_pause.3@EC24_label_pause» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_label_resume` is taken, its send `EC24_label_resume.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:EC24_label_resume.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_label_resume) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_label_resume (r.stateOcc i) t → («UC1_4.1/Q» e) t := fun t h => («EC24_label_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC24_label_resume.3@EC24_label_resume» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_label_resume` is taken, its send `EC24_label_resume.4` via `do_scan` is performed, (`do_scan` has no guaranty). -/
theorem «sends:EC24_label_resume.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_label_resume) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_label_resume (r.stateOcc i) t → («UC1_4.1/Q» e) t := fun t h => («EC24_label_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC24_label_resume.4@EC24_label_resume» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_label_resume` is taken, its send `EC24_label_resume.6` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC24_label_resume.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_label_resume) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_label_resume (r.stateOcc i) t → («UC1_4.1/Q» e) t := fun t h => («EC24_label_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC24_label_resume.6@EC24_label_resume» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_check_pause` is taken, its send `EC24_check_pause.2` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC24_check_pause.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_check_pause) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_check_pause (r.stateOcc i) t → («EC24_wristband_pause.1/W» e) t := fun t h => («EC24_check_pause.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC24_check_pause.2@EC24_check_pause» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_check_pause` is taken, its send `EC24_check_pause.3` via `long_pause` is performed, with `long_pause`'s guaranty true when it starts. -/
theorem «sends:EC24_check_pause.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_check_pause) :
    ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧ («long_pause/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_check_pause (r.stateOcc i) t → («EC24_wristband_pause.1/W» e) t := fun t h => («EC24_check_pause.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC24_check_pause.3@EC24_check_pause» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_check_resume` is taken, its send `EC24_check_resume.2` via `check_prescription` is performed, (`check_prescription` has no guaranty). -/
theorem «sends:EC24_check_resume.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_check_resume) :
    ∃ snd : Occurrence, Occurs e.check_prescription (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_check_resume (r.stateOcc i) t → («UC1_4.1/Q» e) t := fun t h => («EC24_check_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC24_check_resume.2@EC24_check_resume» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_check_resume` is taken, its send `EC24_check_resume.4` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC24_check_resume.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_check_resume) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_check_resume (r.stateOcc i) t → («UC1_4.1/Q» e) t := fun t h => («EC24_check_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC24_check_resume.4@EC24_check_resume» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_vial_pause` is taken, its send `EC24_vial_pause.2` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC24_vial_pause.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_vial_pause) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_vial_pause (r.stateOcc i) t → («EC24_vial_pause.1/W» e) t := fun t h => («EC24_vial_pause.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC24_vial_pause.2@EC24_vial_pause» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_vial_pause` is taken, its send `EC24_vial_pause.3` via `long_pause` is performed, with `long_pause`'s guaranty true when it starts. -/
theorem «sends:EC24_vial_pause.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_vial_pause) :
    ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧ («long_pause/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_vial_pause (r.stateOcc i) t → («EC24_vial_pause.1/W» e) t := fun t h => («EC24_vial_pause.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC24_vial_pause.3@EC24_vial_pause» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_vial_resume` is taken, its send `EC24_vial_resume.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:EC24_vial_resume.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_vial_resume) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_vial_resume (r.stateOcc i) t → («EC24_vial_resume.1/Q» e) t := fun t h => («EC24_vial_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC24_vial_resume.3@EC24_vial_resume» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_vial_resume` is taken, its send `EC24_vial_resume.5` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC24_vial_resume.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_vial_resume) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_vial_resume (r.stateOcc i) t → («EC24_vial_resume.1/Q» e) t := fun t h => («EC24_vial_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC24_vial_resume.5@EC24_vial_resume» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_prime_pause` is taken, its send `EC24_prime_pause.2` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC24_prime_pause.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_prime_pause) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_prime_pause (r.stateOcc i) t → («EC24_vial_pause.1/W» e) t := fun t h => («EC24_prime_pause.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC24_prime_pause.2@EC24_prime_pause» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_prime_pause` is taken, its send `EC24_prime_pause.3` via `long_pause` is performed, with `long_pause`'s guaranty true when it starts. -/
theorem «sends:EC24_prime_pause.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_prime_pause) :
    ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧ («long_pause/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_prime_pause (r.stateOcc i) t → («EC24_vial_pause.1/W» e) t := fun t h => («EC24_prime_pause.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC24_prime_pause.3@EC24_prime_pause» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_prime_resume` is taken, its send `EC24_prime_resume.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:EC24_prime_resume.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_prime_resume) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_prime_resume (r.stateOcc i) t → («EC24_vial_resume.1/Q» e) t := fun t h => («EC24_prime_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC24_prime_resume.3@EC24_prime_resume» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_prime_resume` is taken, its send `EC24_prime_resume.5` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC24_prime_resume.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_prime_resume) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_prime_resume (r.stateOcc i) t → («EC24_vial_resume.1/Q» e) t := fun t h => («EC24_prime_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC24_prime_resume.5@EC24_prime_resume» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_needle_pause` is taken, its send `EC24_needle_pause.2` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC24_needle_pause.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_needle_pause) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_needle_pause (r.stateOcc i) t → («EC24_vial_pause.1/W» e) t := fun t h => («EC24_needle_pause.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC24_needle_pause.2@EC24_needle_pause» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_needle_pause` is taken, its send `EC24_needle_pause.3` via `long_pause` is performed, with `long_pause`'s guaranty true when it starts. -/
theorem «sends:EC24_needle_pause.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_needle_pause) :
    ∃ snd : Occurrence, Occurs e.long_pause (effectiveEnd snd) ∧ («long_pause/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_needle_pause (r.stateOcc i) t → («EC24_vial_pause.1/W» e) t := fun t h => («EC24_needle_pause.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC24_needle_pause.3@EC24_needle_pause» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_needle_resume` is taken, its send `EC24_needle_resume.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:EC24_needle_resume.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_needle_resume) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_needle_resume (r.stateOcc i) t → («EC24_vial_resume.1/Q» e) t := fun t h => («EC24_needle_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC24_needle_resume.3@EC24_needle_resume» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_needle_resume` is taken, its send `EC24_needle_resume.5` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC24_needle_resume.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_needle_resume) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_needle_resume (r.stateOcc i) t → («EC24_vial_resume.1/Q» e) t := fun t h => («EC24_needle_resume.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC24_needle_resume.5@EC24_needle_resume» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_check_okay` is taken, its send `EC24_check_okay.2` via `begin_infusion` is performed, with `begin_infusion`'s guaranty true when it starts. -/
theorem «sends:EC24_check_okay.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_check_okay) :
    ∃ snd : Occurrence, Occurs e.begin_infusion (effectiveEnd snd) ∧ (M_UC1_10_display_insert_vial e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_check_okay (r.stateOcc i) t → («UC1_9c.1/Q» e) t := fun t h => («EC24_check_okay.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC24_check_okay.2@EC24_check_okay» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC24_check_okay` is taken, its send `EC24_check_okay.4` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC24_check_okay.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC24_check_okay) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC24_check_okay (r.stateOcc i) t → («UC1_9c.1/Q» e) t := fun t h => («EC24_check_okay.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC24_check_okay.4@EC24_check_okay» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_16` is taken, its send `UC1_16.2` via `halt_infusion` is performed, (`halt_infusion` has no guaranty). -/
theorem «sends:UC1_16.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_16) :
    ∃ snd : Occurrence, Occurs e.halt_infusion (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_16 (r.stateOcc i) t → («UC1_13.1/Q» e) t := fun t h => («UC1_16.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC1_16.2@UC1_16» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_16` is taken, its send `UC1_16.4` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_16.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_16) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_16 (r.stateOcc i) t → («UC1_13.1/Q» e) t := fun t h => («UC1_16.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC1_16.4@UC1_16» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC7` is taken, its send `UC7.2` via `begin_infusion` is performed, with `begin_infusion`'s guaranty true when it starts. -/
theorem «sends:UC7.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC7) :
    ∃ snd : Occurrence, Occurs e.begin_infusion (effectiveEnd snd) ∧ (M_UC1_10_display_insert_vial e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC7 (r.stateOcc i) t → («UC1_12.1/Q» e) t := fun t h => («UC7.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC7.2@UC7» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC7` is taken, its send `UC7.4` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC7.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC7) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC7 (r.stateOcc i) t → («UC1_12.1/Q» e) t := fun t h => («UC7.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC7.4@UC7» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC5` is taken, its send `UC5.2` via `begin_infusion` is performed, with `begin_infusion`'s guaranty true when it starts. -/
theorem «sends:UC5.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC5) :
    ∃ snd : Occurrence, Occurs e.begin_infusion (effectiveEnd snd) ∧ (M_UC1_10_display_insert_vial e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC5 (r.stateOcc i) t → («UC1_12.1/Q» e) t := fun t h => («UC5.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC5.2@UC5» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC5` is taken, its send `UC5.4` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC5.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC5) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC5 (r.stateOcc i) t → («UC1_12.1/Q» e) t := fun t h => («UC5.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC5.4@UC5» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC20` is taken, its send `EC20.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC20.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC20) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC20 (r.stateOcc i) t → («EC20.1/Q» e) t := fun t h => («EC20.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC20.3@EC20» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC21` is taken, its send `EC21.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC21.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC21) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC21 (r.stateOcc i) t → («EC21.1/Q» e) t := fun t h => («EC21.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC21.3@EC21» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC13` is taken, its send `EC13.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC13.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC13) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC13 (r.stateOcc i) t → («EC13.1/Q» e) t := fun t h => («EC13.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC13.3@EC13» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC13_stop` is taken, its send `EC13_stop.2` via `halt_infusion` is performed, (`halt_infusion` has no guaranty). -/
theorem «sends:EC13_stop.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC13_stop) :
    ∃ snd : Occurrence, Occurs e.halt_infusion (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC13_stop (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («EC13_stop.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC13_stop.2@EC13_stop» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC13_stop` is taken, its send `EC13_stop.4` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC13_stop.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC13_stop) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC13_stop (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («EC13_stop.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC13_stop.4@EC13_stop» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC13_start` is taken, its send `EC13_start.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC13_start.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC13_start) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC13_start (r.stateOcc i) t → («EC13_start.1/Q» e) t := fun t h => («EC13_start.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC13_start.3@EC13_start» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC13_low` is taken, its send `EC13_low.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC13_low.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC13_low) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC13_low (r.stateOcc i) t → («EC20.1/Q» e) t := fun t h => («EC13_low.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC13_low.3@EC13_low» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC13_empty` is taken, its send `EC13_empty.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC13_empty.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC13_empty) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC13_empty (r.stateOcc i) t → («EC21.1/Q» e) t := fun t h => («EC13_empty.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC13_empty.3@EC13_empty» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC13_after_stop` is taken, its send `EC13_after_stop.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC13_after_stop.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC13_after_stop) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC13_after_stop (r.stateOcc i) t → («EC13.1/Q» e) t := fun t h => («EC13_after_stop.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:EC13_after_stop.3@EC13_after_stop» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC13_halt` is taken, its send `EC13_halt.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC13_halt.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC13_halt) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC13_halt (r.stateOcc i) t → («EC13_halt.1/Q» e) t := fun t h => («EC13_halt.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC13_halt.3@EC13_halt» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC20_stop` is taken, its send `EC20_stop.2` via `halt_infusion` is performed, (`halt_infusion` has no guaranty). -/
theorem «sends:EC20_stop.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC20_stop) :
    ∃ snd : Occurrence, Occurs e.halt_infusion (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC20_stop (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («EC20_stop.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC20_stop.2@EC20_stop» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC20_stop` is taken, its send `EC20_stop.4` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC20_stop.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC20_stop) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC20_stop (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («EC20_stop.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC20_stop.4@EC20_stop» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC20_start` is taken, its send `EC20_start.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC20_start.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC20_start) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC20_start (r.stateOcc i) t → («EC13_start.1/Q» e) t := fun t h => («EC20_start.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC20_start.3@EC20_start» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC20_empty` is taken, its send `EC20_empty.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC20_empty.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC20_empty) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC20_empty (r.stateOcc i) t → («EC21.1/Q» e) t := fun t h => («EC20_empty.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC20_empty.3@EC20_empty» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `EC20_halt` is taken, its send `EC20_halt.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:EC20_halt.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.EC20_halt) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.EC20_halt (r.stateOcc i) t → («EC13_halt.1/Q» e) t := fun t h => («EC20_halt.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:EC20_halt.3@EC20_halt» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `KVO` is taken, its send `KVO.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:KVO.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.KVO) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.KVO (r.stateOcc i) t → («KVO.1/Q» e) t := fun t h => («KVO.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:KVO.3@KVO» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `KVO_stop` is taken, its send `KVO_stop.2` via `halt_infusion` is performed, (`halt_infusion` has no guaranty). -/
theorem «sends:KVO_stop.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.KVO_stop) :
    ∃ snd : Occurrence, Occurs e.halt_infusion (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.KVO_stop (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («KVO_stop.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:KVO_stop.2@KVO_stop» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `KVO_stop` is taken, its send `KVO_stop.4` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:KVO_stop.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.KVO_stop) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.KVO_stop (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («KVO_stop.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:KVO_stop.4@KVO_stop» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `KVO_start` is taken, its send `KVO_start.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:KVO_start.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.KVO_start) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.KVO_start (r.stateOcc i) t → («EC13_start.1/Q» e) t := fun t h => («KVO_start.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:KVO_start.3@KVO_start» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `KVO_low` is taken, its send `KVO_low.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:KVO_low.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.KVO_low) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.KVO_low (r.stateOcc i) t → («EC20.1/Q» e) t := fun t h => («KVO_low.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:KVO_low.3@KVO_low» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `KVO_empty` is taken, its send `KVO_empty.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:KVO_empty.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.KVO_empty) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.KVO_empty (r.stateOcc i) t → («EC21.1/Q» e) t := fun t h => («KVO_empty.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:KVO_empty.3@KVO_empty» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `KVO_halt` is taken, its send `KVO_halt.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:KVO_halt.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.KVO_halt) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.KVO_halt (r.stateOcc i) t → («EC13_halt.1/Q» e) t := fun t h => («KVO_halt.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:KVO_halt.3@KVO_halt» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `KVO_after_stop` is taken, its send `KVO_after_stop.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:KVO_after_stop.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.KVO_after_stop) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.KVO_after_stop (r.stateOcc i) t → («KVO.1/Q» e) t := fun t h => («KVO_after_stop.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:KVO_after_stop.3@KVO_after_stop» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `Halt` is taken, its send `Halt.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:Halt.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.Halt) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.Halt (r.stateOcc i) t → («EC13_halt.1/Q» e) t := fun t h => («Halt.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:Halt.3@Halt» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `Halt_after_stop` is taken, its send `Halt_after_stop.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:Halt_after_stop.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.Halt_after_stop) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.Halt_after_stop (r.stateOcc i) t → («EC13_halt.1/Q» e) t := fun t h => («Halt_after_stop.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:Halt_after_stop.3@Halt_after_stop» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_17a` is taken, its send `UC1_17a.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_17a.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_17a) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_17a (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («UC1_17a.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:UC1_17a.3@UC1_17a» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_17` is taken, its send `UC1_17.2` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:UC1_17.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_17) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_17 (r.stateOcc i) t → (fun _ => True) t := fun t h => h.2
  exact «out:UC1_17.2@UC1_17» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_17` is taken, its send `UC1_17.4` via `sound_type` is performed, (`sound_type` has no guaranty). -/
theorem «sends:UC1_17.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_17) :
    ∃ snd : Occurrence, Occurs e.sound_type (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_17 (r.stateOcc i) t → (fun _ => True) t := fun t h => h.2
  exact «out:UC1_17.4@UC1_17» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_18` is taken, its send `UC1_18.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:UC1_18.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_18) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_18 (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («UC1_18.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_18.3@UC1_18» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_18` is taken, its send `UC1_18.7` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_18.7» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_18) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_18 (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («UC1_18.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_18.7@UC1_18» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC8_4` is taken, its send `UC8_4.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:UC8_4.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC8_4) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC8_4 (r.stateOcc i) t → («UC8_4.1/Q» e) t := fun t h => («UC8_4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC8_4.3@UC8_4» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC8_4` is taken, its send `UC8_4.4` via `begin_flushing` is performed, (`begin_flushing` has no guaranty). -/
theorem «sends:UC8_4.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC8_4) :
    ∃ snd : Occurrence, Occurs e.begin_flushing (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC8_4 (r.stateOcc i) t → («UC8_4.1/Q» e) t := fun t h => («UC8_4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC8_4.4@UC8_4» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC8_4` is taken, its send `UC8_4.6` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC8_4.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC8_4) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC8_4 (r.stateOcc i) t → («UC8_4.1/Q» e) t := fun t h => («UC8_4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC8_4.6@UC8_4» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC8_5` is taken, its send `UC8_5.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:UC8_5.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC8_5) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC8_5 (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («UC8_5.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC8_5.3@UC8_5» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC8_5` is taken, its send `UC8_5.4` via `end_flushing` is performed, (`end_flushing` has no guaranty). -/
theorem «sends:UC8_5.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC8_5) :
    ∃ snd : Occurrence, Occurs e.end_flushing (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC8_5 (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («UC8_5.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC8_5.4@UC8_5» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC8_5` is taken, its send `UC8_5.6` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC8_5.6» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC8_5) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC8_5 (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («UC8_5.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC8_5.6@UC8_5» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_19` is taken, its send `UC1_19.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:UC1_19.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_19) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_19 (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («UC1_19.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_19.3@UC1_19» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_19` is taken, its send `UC1_19.5` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_19.5» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_19) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_19 (r.stateOcc i) t → («UC1_2.1/Q» e) t := fun t h => («UC1_19.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_19.5@UC1_19» e eff hs (hc (hpre _ hP))

open BT_2.Boss_Thread.i in
/-- Whenever `UC1_19a` is taken, its send `UC1_19a.3` via `log_event` is performed, (`log_event` has no guaranty). -/
theorem «sends:UC1_19a.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.UC1_1_press_power_switch ∧ assertion e .UC1_1_press_power_switch (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.UC1_19a) :
    ∃ snd : Occurrence, Occurs e.log_event (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (BT_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.UC1_19a (r.stateOcc i) t → («UC1_19a.1/Q» e) t := fun t h => («UC1_19a.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:UC1_19a.3@UC1_19a» e eff hs (hc (hpre _ hP))

end BT
