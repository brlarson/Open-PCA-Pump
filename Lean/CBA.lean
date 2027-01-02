import PO
import CBA_2
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-!
# CBA:  Clinician_Bolus_Authorizer.i is correct

Written by the SFS Proof Assistant's `Correct.py` from `CBA_0.po` .. `CBA_2.po`, its obligations
proved in `CBA_2.lean`:  regenerate it, rather than edit it, when they change.

- `machine`:  Clinician_Bolus_Authorizer.i's state machine as `PO.Machine` sees it:  8 states, 5 of them complete,
  and 17 transitions;
- `vc_transition`:  each transition's VC from its obligations, each rule of its reduction one of
  `PO`'s or `SFS`'s soundness lemmas, the semantics of each action of its effect what the
  transition's performance does (`performs`);  what its precondition gives is taken at the
  dispatch, where its `NoneSince` holds, and only that is carried into the effect;
- `vcs`:  with each complete state's invariant VC and each Serban's theorem;
- `CBA_correct`:  every run of it that starts in `powerOn` is correct (`PO.machine_correct`).

Each condition is the term `cond%` elaborates its formula to, read back from Lean, so that
`po_apply` unifies it with the obligations' theorems.
-/

namespace CBA

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Clinician_Bolus_Authorizer.i's features, as its obligations bind them, and its assumptions (VCgen's, every
obligation's `A`), which hold at every instant. -/
structure Env where
  cp_clinician_request_bolus : Occurrence
  authentication_pass : Occurrence
  LONG_PAUSE : KerML.Root.Element
  iPCA_Assertions : Occurrence
  itm : KerML.Root.Element
  value : KerML.Root.Element
  pumping_mode : Occurrence
  LAST_ACTION_A : KerML.Root.Element
  incomingBuffer : KerML.Root.Element
  elements : KerML.Root.Element
  stop_button_pressed : Occurrence
  do_scan : Occurrence
  scan_done : Occurrence
  authenticate_clinician : Occurrence
  authentication_fail : Occurrence
  start_button_pressed : Occurrence
  long_pause : Occurrence
  display_message : Occurrence
  clinician_request_bolus : Occurrence
  assume : ∀ condNow : Time,
    Assert.DSLAnd.conj (TimedOut {authentication_pass} (180.0 : ℝ) condNow → Assert.DSLEq.eq (Get
    iPCA_Assertions LONG_PAUSE condNow) trueItem) (Assert.DSLEq.eq (GetIn pumping_mode itm value
    condNow) (if Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow)
    (enumItem "LastAction" "SafetyStopPump")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction" "StopButton")) (Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction"
    "EndPriming")) (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem
    "LastAction" "PowerOn")))) then enumItem "PumpingMode" "Off" else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction"
    "KVOcommand")) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow)
    (enumItem "LastAction" "KVOalarm")) (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow)
    (enumItem "LastAction" "TooMuchJuice"))) then enumItem "PumpingMode" "KVO" else if
    Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction"
    "PatientButton") then enumItem "PumpingMode" "Patient_Bolus" else if Assert.DSLOr.disj
    (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction"
    "StartSquareBolus")) (Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem
    "LastAction" "ResumeSquareBolus")) then enumItem "PumpingMode" "Clinician_Bolus" else if
    Assert.DSLEq.eq (Get iPCA_Assertions LAST_ACTION_A condNow) (enumItem "LastAction"
    "StartPriming") then enumItem "PumpingMode" "Priming" else enumItem "PumpingMode" "Basal"))

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `scan`s guard. -/
def X_scan (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value condNow) (enumItem "PumpingMode" "Basal")

/-- `not_basal`s guard. -/
def X_not_basal (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value condNow) (enumItem
    "PumpingMode" "Basal"))

/-- `begin_bolus`s guard. -/
def X_begin_bolus (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value condNow) (enumItem "PumpingMode" "Basal")

/-- `rate_changed`s guard. -/
def X_rate_changed (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value condNow) (enumItem
    "PumpingMode" "Basal"))

/-- `request`'s condition (its source's occurrence `o`). -/
def X_request (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.cp_clinician_request_bolus) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.cp_clinician_request_bolus e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.cp_clinician_request_bolus) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.cp_clinician_request_bolus e.incomingBuffer e.elements u))))

/-- `scanned`'s condition (its source's occurrence `o`). -/
def X_scanned (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.scan_done) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.scan_done e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.scan_done) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.scan_done
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (TimedOut {e.do_scan} (180.0 : ℝ) u)
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer e.elements u))))))

/-- `pass`'s condition (its source's occurrence `o`). -/
def X_pass (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (TimedOut {e.authenticate_clinician} (180.0 : ℝ) u) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))))))

/-- `fail`'s condition (its source's occurrence `o`). -/
def X_fail (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (TimedOut {e.authenticate_clinician} (180.0 : ℝ) u) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))))))

/-- `start_`'s condition (its source's occurrence `o`). -/
def X_start_ (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (TimedOut {e.authentication_pass} (180.0 : ℝ) u) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.stop_button_pressed e.incomingBuffer e.elements u))))))

/-- `stall`'s condition (its source's occurrence `o`). -/
def X_stall (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.authentication_pass} (180.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth
    o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.start_button_pressed e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (TimedOut
    {e.authentication_pass} (180.0 : ℝ) u) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed
    e.incomingBuffer e.elements u))))))

/-- `displayed`'s condition (its source's occurrence `o`). -/
def X_displayed (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.long_pause} (3.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o) condNow,
    Assert.DSLNot.neg (TimedOut {e.long_pause} (3.0 : ℝ) u))

/-- `no_badge`'s condition (its source's occurrence `o`). -/
def X_no_badge (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.do_scan} (180.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o) condNow,
    Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.scan_done) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.scan_done e.incomingBuffer
    e.elements u))) (Assert.DSLOr.disj (TimedOut {e.do_scan} (180.0 : ℝ) u) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.stop_button_pressed e.incomingBuffer e.elements u))))))

/-- `no_answer`'s condition (its source's occurrence `o`). -/
def X_no_answer (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.authenticate_clinician} (180.0 : ℝ) condNow) (∀ u ∈ Set.Ico
    (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.authentication_pass e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.authentication_fail) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.authentication_fail e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (TimedOut
    {e.authenticate_clinician} (180.0 : ℝ) u) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed
    e.incomingBuffer e.elements u)))))))

/-- `stop_scanning`'s condition (its source's occurrence `o`). -/
def X_stop_scanning (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.scan_done) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.scan_done e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (TimedOut {e.do_scan} (180.0 : ℝ) u) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed
    e.incomingBuffer e.elements u))))))

/-- `stop_authenticating`'s condition (its source's occurrence `o`). -/
def X_stop_authenticating (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer e.elements
    u))) (Assert.DSLOr.disj (TimedOut {e.authenticate_clinician} (180.0 : ℝ) u) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.stop_button_pressed e.incomingBuffer e.elements u)))))))

/-- `stop_authenticated`'s condition (its source's occurrence `o`). -/
def X_stop_authenticated (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (TimedOut {e.authentication_pass} (180.0 : ℝ) u) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.stop_button_pressed e.incomingBuffer e.elements u))))))

/-- `requested/serban`:  << (I[[pumping_mode::itm::value,now]] = PumpingMode::Basal) or (not (I[[pumping_mode::itm::value,now]] = PumpingMode::Basal)) >> -/
def «requested/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value condNow) (enumItem
    "PumpingMode" "Basal")) (Assert.DSLNot.neg (Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value
    condNow) (enumItem "PumpingMode" "Basal")))

/-- `scan/P`:  << I[[pumping_mode::itm::value,now]] = PumpingMode::Basal >> -/
def «scan/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.pumping_mode e.itm e.value condNow) (enumItem "PumpingMode" "Basal")

/-- `scan.1/Q`:  << I[[display_message::itm::value,now]] = Message::Scan_Badge >> -/
def «scan.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "Scan_Badge")

/-- `scan.1/W`:  << (Message::Scan_Badge) = Message::Scan_Badge >> -/
def «scan.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Scan_Badge") (enumItem "Message" "Scan_Badge")

/-- `scanned.1/Q`:  << scan_done@now >> -/
def «scanned.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.scan_done) condNow

/-- `pass.1/Q`:  << authentication_pass@now >> -/
def «pass.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.authentication_pass) condNow

/-- `pass.2/Q`:  << I[[display_message::itm::value,now]] = Message::Press_Start_To_Begin_Bolus >> -/
def «pass.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "Press_Start_To_Begin_Bolus")

/-- `pass.2/W`:  << (Message::Press_Start_To_Begin_Bolus) = Message::Press_Start_To_Begin_Bolus >> -/
def «pass.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Press_Start_To_Begin_Bolus") (enumItem "Message"
    "Press_Start_To_Begin_Bolus")

/-- `fail.1/Q`:  << authentication_fail@now >> -/
def «fail.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.authentication_fail) condNow

/-- `fail.2/Q`:  << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >> -/
def «fail.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "Clinician_Not_Authenticated")

/-- `fail.2/W`:  << (Message::Clinician_Not_Authenticated) = Message::Clinician_Not_Authenticated >> -/
def «fail.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Clinician_Not_Authenticated") (enumItem "Message"
    "Clinician_Not_Authenticated")

/-- `start_.1/Q`:  << start_button_pressed@now >> -/
def «start_.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.start_button_pressed) condNow

/-- `start_.2/Q`:  << I[[display_message::itm::value,now]] = Message::No_Message >> -/
def «start_.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "No_Message")

/-- `start_.2/W`:  << (Message::No_Message) = Message::No_Message >> -/
def «start_.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "No_Message") (enumItem "Message" "No_Message")

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `request`:  `first start; then accept AadlEvent via cp_clinician_request_bolus; then done;` does. -/
def «sem:request» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `scan.1`:  `assign display_message.itm.value := iPCA_Types::Message::Scan_Badge` does. -/
def «sem:scan.1» (e : Env) (a : Occurrence) : Prop :=
  ((«scan.1/W» e) (birth a) → («scan.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `scan.2`:  `send display_message.itm via display_message` does. -/
def «sem:scan.2» (e : Env) (a : Occurrence) : Prop :=
  ((«scan.1/Q» e) (birth a) → («scan.1/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `scan.3`:  `send new AadlEvent() via do_scan` does. -/
def «sem:scan.3» (e : Env) (a : Occurrence) : Prop :=
  ((«scan.1/Q» e) (birth a) → («scan.1/Q» e) (effectiveEnd a)) ∧ Occurs e.do_scan (effectiveEnd a)

/-- What a performance `a` of `scan`:  `first start; then assign display_message.itm.value := iPCA_Types::Message::Scan_` does. -/
def «sem:scan» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («scan/P» e) a a1 ∧ Carry («scan.1/Q» e) a1 a2 ∧ Carry («scan.1/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:scan.1» e a1 ∧ «sem:scan.2» e a2 ∧ «sem:scan.3» e a3

/-- What a performance `a` of `scanned.1`:  `accept AadlEvent via scan_done` does. -/
def «sem:scanned.1» (e : Env) (a : Occurrence) : Prop :=
  ((«scanned.1/Q» e) (birth a) → («scanned.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `scanned.2`:  `send new AadlEvent() via authenticate_clinician` does. -/
def «sem:scanned.2» (e : Env) (a : Occurrence) : Prop :=
  ((«scanned.1/Q» e) (birth a) → («scanned.1/Q» e) (effectiveEnd a)) ∧ Occurs e.authenticate_clinician (effectiveEnd a)

/-- What a performance `a` of `scanned`:  `first start; then accept AadlEvent via scan_done { @Assert{k=AssertKind::post; f` does. -/
def «sem:scanned» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («scanned.1/Q» e) a a1 ∧ Carry («scanned.1/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:scanned.1» e a1 ∧ «sem:scanned.2» e a2

/-- What a performance `a` of `pass.1`:  `accept AadlEvent via authentication_pass` does. -/
def «sem:pass.1» (e : Env) (a : Occurrence) : Prop :=
  ((«pass.1/Q» e) (birth a) → («pass.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pass.2`:  `assign display_message.itm.value := iPCA_Types::Message::Press_Start_To_Begin_Bo` does. -/
def «sem:pass.2» (e : Env) (a : Occurrence) : Prop :=
  ((«pass.2/W» e) (birth a) → («pass.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pass.3`:  `send display_message.itm via display_message` does. -/
def «sem:pass.3» (e : Env) (a : Occurrence) : Prop :=
  ((«pass.2/Q» e) (birth a) → («pass.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `pass`:  `first start; then accept AadlEvent via authentication_pass { @Assert{k=AssertKin` does. -/
def «sem:pass» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («pass.1/Q» e) a a1 ∧ Carry («pass.1/Q» e) a1 a2 ∧ Carry («pass.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:pass.1» e a1 ∧ «sem:pass.2» e a2 ∧ «sem:pass.3» e a3

/-- What a performance `a` of `fail.1`:  `accept AadlEvent via authentication_fail` does. -/
def «sem:fail.1» (e : Env) (a : Occurrence) : Prop :=
  ((«fail.1/Q» e) (birth a) → («fail.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `fail.2`:  `assign display_message.itm.value := iPCA_Types::Message::Clinician_Not_Authentic` does. -/
def «sem:fail.2» (e : Env) (a : Occurrence) : Prop :=
  ((«fail.2/W» e) (birth a) → («fail.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `fail.3`:  `send display_message.itm via display_message` does. -/
def «sem:fail.3» (e : Env) (a : Occurrence) : Prop :=
  ((«fail.2/Q» e) (birth a) → («fail.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `fail`:  `first start; then accept AadlEvent via authentication_fail { @Assert{k=AssertKin` does. -/
def «sem:fail» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («fail.1/Q» e) a a1 ∧ Carry («fail.1/Q» e) a1 a2 ∧ Carry («fail.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:fail.1» e a1 ∧ «sem:fail.2» e a2 ∧ «sem:fail.3» e a3

/-- What a performance `a` of `start_.1`:  `accept AadlEvent via start_button_pressed` does. -/
def «sem:start_.1» (e : Env) (a : Occurrence) : Prop :=
  ((«start_.1/Q» e) (birth a) → («start_.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `start_.2`:  `assign display_message.itm.value := iPCA_Types::Message::No_Message` does. -/
def «sem:start_.2» (e : Env) (a : Occurrence) : Prop :=
  ((«start_.2/W» e) (birth a) → («start_.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `start_.3`:  `send display_message.itm via display_message` does. -/
def «sem:start_.3» (e : Env) (a : Occurrence) : Prop :=
  ((«start_.2/Q» e) (birth a) → («start_.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `start_`:  `first start; then accept AadlEvent via start_button_pressed { @Assert{k=AssertKi` does. -/
def «sem:start_» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («start_.1/Q» e) a a1 ∧ Carry («start_.1/Q» e) a1 a2 ∧ Carry («start_.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:start_.1» e a1 ∧ «sem:start_.2» e a2 ∧ «sem:start_.3» e a3

/-- What a performance `a` of `begin_bolus.1`:  `send new AadlEvent() via clinician_request_bolus` does. -/
def «sem:begin_bolus.1» (e : Env) (a : Occurrence) : Prop :=
  ((«scan/P» e) (birth a) → («scan/P» e) (effectiveEnd a)) ∧ Occurs e.clinician_request_bolus (effectiveEnd a)

/-- What a performance `a` of `begin_bolus`:  `first start; then send new AadlEvent() via clinician_request_bolus; then done;` does. -/
def «sem:begin_bolus» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («scan/P» e) a a1 ∧ CarryDone (fun _ => True) a1 a ∧
    «sem:begin_bolus.1» e a1

/-- What a performance `a` of `stall`:  `first start; then send new AadlEvent() via long_pause { @Assert{k=AssertKind::po` does. -/
def «sem:stall» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `displayed.1`:  `assign display_message.itm.value := iPCA_Types::Message::No_Message` does. -/
def «sem:displayed.1» (e : Env) (a : Occurrence) : Prop :=
  ((«start_.2/W» e) (birth a) → («start_.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `displayed.2`:  `send display_message.itm via display_message` does. -/
def «sem:displayed.2» (e : Env) (a : Occurrence) : Prop :=
  ((«start_.2/Q» e) (birth a) → («start_.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `displayed`:  `first start; then assign display_message.itm.value := iPCA_Types::Message::No_Me` does. -/
def «sem:displayed» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («start_.2/W» e) a a1 ∧ Carry («start_.2/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:displayed.1» e a1 ∧ «sem:displayed.2» e a2

/-- What a performance `a` of `no_badge.1`:  `assign display_message.itm.value := iPCA_Types::Message::No_Message` does. -/
def «sem:no_badge.1» (e : Env) (a : Occurrence) : Prop :=
  ((«start_.2/W» e) (birth a) → («start_.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `no_badge.2`:  `send display_message.itm via display_message` does. -/
def «sem:no_badge.2» (e : Env) (a : Occurrence) : Prop :=
  ((«start_.2/Q» e) (birth a) → («start_.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `no_badge`:  `first start; then assign display_message.itm.value := iPCA_Types::Message::No_Me` does. -/
def «sem:no_badge» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («start_.2/W» e) a a1 ∧ Carry («start_.2/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:no_badge.1» e a1 ∧ «sem:no_badge.2» e a2

/-- What a performance `a` of `no_answer.1`:  `assign display_message.itm.value := iPCA_Types::Message::No_Message` does. -/
def «sem:no_answer.1» (e : Env) (a : Occurrence) : Prop :=
  ((«start_.2/W» e) (birth a) → («start_.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `no_answer.2`:  `send display_message.itm via display_message` does. -/
def «sem:no_answer.2» (e : Env) (a : Occurrence) : Prop :=
  ((«start_.2/Q» e) (birth a) → («start_.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `no_answer`:  `first start; then assign display_message.itm.value := iPCA_Types::Message::No_Me` does. -/
def «sem:no_answer» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («start_.2/W» e) a a1 ∧ Carry («start_.2/Q» e) a1 a2 ∧ CarryDone (fun _ => True) a2 a ∧
    «sem:no_answer.1» e a1 ∧ «sem:no_answer.2» e a2

/-- What a performance `a` of `stop_scanning`:  `first start; then accept AadlEvent via stop_button_pressed; then done;` does. -/
def «sem:stop_scanning» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `stop_authenticating`:  `first start; then accept AadlEvent via stop_button_pressed; then done;` does. -/
def «sem:stop_authenticating» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `stop_authenticated`:  `first start; then accept AadlEvent via stop_button_pressed; then done;` does. -/
def «sem:stop_authenticated» (e : Env) (a : Occurrence) : Prop :=
  True

open CBA_2.Clinician_Bolus_Authorizer.i in
section
theorem «tri:request» (e : Env) (a : Occurrence) (h : «sem:request» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:scan.1» (e : Env) (a : Occurrence) (h : «sem:scan.1» e a) :
    Triple («scan/P» e) a («scan.1/Q» e) :=
  reduce_assignment h (fun t h => («scan.1.1» _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:scan.2» (e : Env) (a : Occurrence) (h : «sem:scan.2» e a) :
    Triple («scan.1/Q» e) a («scan.1/Q» e) :=
  (reduce_send_event_port (M := («scan.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («scan.2.1» _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:scan.3» (e : Env) (a : Occurrence) (h : «sem:scan.3» e a) :
    Triple («scan.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:scan» (e : Env) (a : Occurrence) (h : «sem:scan» e a) :
    Triple («scan/P» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:scanned.1» (e : Env) (a : Occurrence) (h : «sem:scanned.1» e a) :
    Triple («scanned.1/Q» e) a («scanned.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:scanned.2» (e : Env) (a : Occurrence) (h : «sem:scanned.2» e a) :
    Triple («scanned.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:scanned» (e : Env) (a : Occurrence) (h : «sem:scanned» e a) :
    Triple («scanned.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:pass.1» (e : Env) (a : Occurrence) (h : «sem:pass.1» e a) :
    Triple («pass.1/Q» e) a («pass.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:pass.2» (e : Env) (a : Occurrence) (h : «sem:pass.2» e a) :
    Triple («pass.1/Q» e) a («pass.2/Q» e) :=
  reduce_assignment h (fun t h => («pass.2.1» _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:pass.3» (e : Env) (a : Occurrence) (h : «sem:pass.3» e a) :
    Triple («pass.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:pass» (e : Env) (a : Occurrence) (h : «sem:pass» e a) :
    Triple («pass.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:fail.1» (e : Env) (a : Occurrence) (h : «sem:fail.1» e a) :
    Triple («fail.1/Q» e) a («fail.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:fail.2» (e : Env) (a : Occurrence) (h : «sem:fail.2» e a) :
    Triple («fail.1/Q» e) a («fail.2/Q» e) :=
  reduce_assignment h (fun t h => («fail.2.1» _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:fail.3» (e : Env) (a : Occurrence) (h : «sem:fail.3» e a) :
    Triple («fail.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:fail» (e : Env) (a : Occurrence) (h : «sem:fail» e a) :
    Triple («fail.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:start_.1» (e : Env) (a : Occurrence) (h : «sem:start_.1» e a) :
    Triple («start_.1/Q» e) a («start_.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:start_.2» (e : Env) (a : Occurrence) (h : «sem:start_.2» e a) :
    Triple («start_.1/Q» e) a («start_.2/Q» e) :=
  reduce_assignment h (fun t h => («start_.2.1» _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:start_.3» (e : Env) (a : Occurrence) (h : «sem:start_.3» e a) :
    Triple («start_.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:start_» (e : Env) (a : Occurrence) (h : «sem:start_» e a) :
    Triple («start_.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:begin_bolus.1» (e : Env) (a : Occurrence) (h : «sem:begin_bolus.1» e a) :
    Triple («scan/P» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:begin_bolus» (e : Env) (a : Occurrence) (h : «sem:begin_bolus» e a) :
    Triple («scan/P» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:stall» (e : Env) (a : Occurrence) (h : «sem:stall» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:displayed.1» (e : Env) (a : Occurrence) (h : «sem:displayed.1» e a) :
    Triple («start_.2/W» e) a («start_.2/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:displayed.2» (e : Env) (a : Occurrence) (h : «sem:displayed.2» e a) :
    Triple («start_.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:displayed» (e : Env) (a : Occurrence) (h : «sem:displayed» e a) :
    Triple («start_.2/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:no_badge.1» (e : Env) (a : Occurrence) (h : «sem:no_badge.1» e a) :
    Triple («start_.2/W» e) a («start_.2/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:no_badge.2» (e : Env) (a : Occurrence) (h : «sem:no_badge.2» e a) :
    Triple («start_.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:no_badge» (e : Env) (a : Occurrence) (h : «sem:no_badge» e a) :
    Triple («start_.2/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:no_answer.1» (e : Env) (a : Occurrence) (h : «sem:no_answer.1» e a) :
    Triple («start_.2/W» e) a («start_.2/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:no_answer.2» (e : Env) (a : Occurrence) (h : «sem:no_answer.2» e a) :
    Triple («start_.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:no_answer» (e : Env) (a : Occurrence) (h : «sem:no_answer» e a) :
    Triple («start_.2/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:stop_scanning» (e : Env) (a : Occurrence) (h : «sem:stop_scanning» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:stop_authenticating» (e : Env) (a : Occurrence) (h : «sem:stop_authenticating» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:stop_authenticated» (e : Env) (a : Occurrence) (h : «sem:stop_authenticated» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

/-! ### Reaching each send:  a performance of each node above it, its P true when it starts,
sends, with the port's guaranty true when the send starts -/

theorem «out:scan.2@scan.2» (e : Env) (a : Occurrence) (h : «sem:scan.2» e a) (hP : («scan.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:scan.2@scan» (e : Env) (a : Occurrence) (h : «sem:scan» e a) (hP : («scan/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:scan.1» e a1 hs1 p1)
     exact «out:scan.2@scan.2» e a2 hs2 p2

theorem «out:scan.3@scan.3» (e : Env) (a : Occurrence) (h : «sem:scan.3» e a) (hP : («scan.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:scan.3@scan» (e : Env) (a : Occurrence) (h : «sem:scan» e a) (hP : («scan/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:scan.1» e a1 hs1 p1)
     have p3 := hc2 («tri:scan.2» e a2 hs2 p2)
     exact «out:scan.3@scan.3» e a3 hs3 p3

theorem «out:scanned.2@scanned.2» (e : Env) (a : Occurrence) (h : «sem:scanned.2» e a) (hP : («scanned.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.authenticate_clinician (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:scanned.2@scanned» (e : Env) (a : Occurrence) (h : «sem:scanned» e a) (hP : («scanned.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.authenticate_clinician (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:scanned.1» e a1 hs1 p1)
     exact «out:scanned.2@scanned.2» e a2 hs2 p2

theorem «out:pass.3@pass.3» (e : Env) (a : Occurrence) (h : «sem:pass.3» e a) (hP : («pass.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:pass.3@pass» (e : Env) (a : Occurrence) (h : «sem:pass» e a) (hP : («pass.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:pass.1» e a1 hs1 p1)
     have p3 := hc2 («tri:pass.2» e a2 hs2 p2)
     exact «out:pass.3@pass.3» e a3 hs3 p3

theorem «out:fail.3@fail.3» (e : Env) (a : Occurrence) (h : «sem:fail.3» e a) (hP : («fail.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:fail.3@fail» (e : Env) (a : Occurrence) (h : «sem:fail» e a) (hP : («fail.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:fail.1» e a1 hs1 p1)
     have p3 := hc2 («tri:fail.2» e a2 hs2 p2)
     exact «out:fail.3@fail.3» e a3 hs3 p3

theorem «out:start_.3@start_.3» (e : Env) (a : Occurrence) (h : «sem:start_.3» e a) (hP : («start_.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:start_.3@start_» (e : Env) (a : Occurrence) (h : «sem:start_» e a) (hP : («start_.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:start_.1» e a1 hs1 p1)
     have p3 := hc2 («tri:start_.2» e a2 hs2 p2)
     exact «out:start_.3@start_.3» e a3 hs3 p3

theorem «out:begin_bolus.1@begin_bolus.1» (e : Env) (a : Occurrence) (h : «sem:begin_bolus.1» e a) (hP : («scan/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.clinician_request_bolus (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:begin_bolus.1@begin_bolus» (e : Env) (a : Occurrence) (h : «sem:begin_bolus» e a) (hP : («scan/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.clinician_request_bolus (effectiveEnd snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst hP
     exact «out:begin_bolus.1@begin_bolus.1» e a1 hs1 p1

theorem «out:displayed.2@displayed.2» (e : Env) (a : Occurrence) (h : «sem:displayed.2» e a) (hP : («start_.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:displayed.2@displayed» (e : Env) (a : Occurrence) (h : «sem:displayed» e a) (hP : («start_.2/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:displayed.1» e a1 hs1 p1)
     exact «out:displayed.2@displayed.2» e a2 hs2 p2

theorem «out:no_badge.2@no_badge.2» (e : Env) (a : Occurrence) (h : «sem:no_badge.2» e a) (hP : («start_.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:no_badge.2@no_badge» (e : Env) (a : Occurrence) (h : «sem:no_badge» e a) (hP : («start_.2/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:no_badge.1» e a1 hs1 p1)
     exact «out:no_badge.2@no_badge.2» e a2 hs2 p2

theorem «out:no_answer.2@no_answer.2» (e : Env) (a : Occurrence) (h : «sem:no_answer.2» e a) (hP : («start_.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:no_answer.2@no_answer» (e : Env) (a : Occurrence) (h : «sem:no_answer» e a) (hP : («start_.2/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:no_answer.1» e a1 hs1 p1)
     exact «out:no_answer.2@no_answer.2» e a2 hs2 p2

end

/-! ## Its state machine -/

inductive State | powerOn | ready | requested | scanning | authenticating | authenticated | started | timed_out

inductive Trans
  | begin
  | request
  | scan
  | not_basal
  | scanned
  | pass
  | fail
  | start_
  | begin_bolus
  | rate_changed
  | stall
  | displayed
  | no_badge
  | no_answer
  | stop_scanning
  | stop_authenticating
  | stop_authenticated

def assertion (e : Env) : State → Condition
  | .powerOn => (fun _ => True)
  | .ready => (fun _ => True)
  | .requested => (fun _ => True)
  | .scanning => (fun _ => True)
  | .authenticating => (fun _ => True)
  | .authenticated => (fun _ => True)
  | .started => (fun _ => True)
  | .timed_out => (fun _ => True)

def source : Trans → State
  | .begin => .powerOn
  | .request => .ready
  | .scan => .requested
  | .not_basal => .requested
  | .scanned => .scanning
  | .pass => .authenticating
  | .fail => .authenticating
  | .start_ => .authenticated
  | .begin_bolus => .started
  | .rate_changed => .started
  | .stall => .authenticated
  | .displayed => .timed_out
  | .no_badge => .scanning
  | .no_answer => .authenticating
  | .stop_scanning => .scanning
  | .stop_authenticating => .authenticating
  | .stop_authenticated => .authenticated

def target : Trans → State
  | .begin => .ready
  | .request => .requested
  | .scan => .scanning
  | .not_basal => .ready
  | .scanned => .authenticating
  | .pass => .authenticated
  | .fail => .ready
  | .start_ => .started
  | .begin_bolus => .ready
  | .rate_changed => .ready
  | .stall => .timed_out
  | .displayed => .ready
  | .no_badge => .ready
  | .no_answer => .ready
  | .stop_scanning => .ready
  | .stop_authenticating => .ready
  | .stop_authenticated => .ready

def condition (e : Env) : Trans → Occurrence → Condition
  | .begin, _ => (fun _ => True)
  | .request, o => (X_request e o)
  | .scan, _ => (X_scan e)
  | .not_basal, _ => (X_not_basal e)
  | .scanned, o => (X_scanned e o)
  | .pass, o => (X_pass e o)
  | .fail, o => (X_fail e o)
  | .start_, o => (X_start_ e o)
  | .begin_bolus, _ => (X_begin_bolus e)
  | .rate_changed, _ => (X_rate_changed e)
  | .stall, o => (X_stall e o)
  | .displayed, o => (X_displayed e o)
  | .no_badge, o => (X_no_badge e o)
  | .no_answer, o => (X_no_answer e o)
  | .stop_scanning, o => (X_stop_scanning e o)
  | .stop_authenticating, o => (X_stop_authenticating e o)
  | .stop_authenticated, o => (X_stop_authenticated e o)

def complete : State → Prop
  | .powerOn => False
  | .ready => True
  | .requested => False
  | .scanning => True
  | .authenticating => True
  | .authenticated => True
  | .started => False
  | .timed_out => True

def execution : State → Prop
  | .powerOn => True
  | .ready => False
  | .requested => True
  | .scanning => False
  | .authenticating => False
  | .authenticated => False
  | .started => True
  | .timed_out => False

/-- What a performance `a` of each transition does:  its effect `eff`, what its precondition
gives at the dispatch carried to `eff`'s start, and what each of `eff`'s actions does. -/
def performs (e : Env) : Trans → Occurrence → Occurrence → Prop
  | .begin, _, _ => True
  | .request, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:request» e eff
  | .scan, _, a => ∃ eff : Occurrence, CarryTest («scan/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:scan» e eff
  | .not_basal, _, _ => True
  | .scanned, _, a => ∃ eff : Occurrence, CarryTest («scanned.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:scanned» e eff
  | .pass, _, a => ∃ eff : Occurrence, CarryTest («pass.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:pass» e eff
  | .fail, _, a => ∃ eff : Occurrence, CarryTest («fail.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:fail» e eff
  | .start_, _, a => ∃ eff : Occurrence, CarryTest («start_.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:start_» e eff
  | .begin_bolus, _, a => ∃ eff : Occurrence, CarryTest («scan/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:begin_bolus» e eff
  | .rate_changed, _, _ => True
  | .stall, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:stall» e eff
  | .displayed, _, a => ∃ eff : Occurrence, CarryTest («start_.2/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:displayed» e eff
  | .no_badge, _, a => ∃ eff : Occurrence, CarryTest («start_.2/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:no_badge» e eff
  | .no_answer, _, a => ∃ eff : Occurrence, CarryTest («start_.2/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:no_answer» e eff
  | .stop_scanning, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:stop_scanning» e eff
  | .stop_authenticating, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:stop_authenticating» e eff
  | .stop_authenticated, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:stop_authenticated» e eff

/-- Clinician_Bolus_Authorizer.i's state machine as `PO.Machine` sees it. -/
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

open CBA_2.Clinician_Bolus_Authorizer.i in
theorem vc_transition (e : Env) (τ : Trans) (o a : Occurrence) (hp : performs e τ o a) :
    Triple ((machine e).pre τ o) a (assertion e (target τ)) := by
  cases τ
  · -- begin:  powerOn -> ready
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- request:  ready -> requested
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.request o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:request» e eff hs (hc (hpre _ hP))
  · -- scan:  requested -> scanning
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.scan o t → («scan/P» e) t := fun t h => h.2
    exact fun hP => he ▸ «tri:scan» e eff hs (hc (hpre _ hP))
  · -- not_basal:  requested -> ready
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- scanned:  scanning -> authenticating
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.scanned o t → («scanned.1/Q» e) t := fun t h => («scanned.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:scanned» e eff hs (hc (hpre _ hP))
  · -- pass:  authenticating -> authenticated
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.pass o t → («pass.1/Q» e) t := fun t h => («pass.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:pass» e eff hs (hc (hpre _ hP))
  · -- fail:  authenticating -> ready
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.fail o t → («fail.1/Q» e) t := fun t h => («fail.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:fail» e eff hs (hc (hpre _ hP))
  · -- start_:  authenticated -> started
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.start_ o t → («start_.1/Q» e) t := fun t h => («start_.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:start_» e eff hs (hc (hpre _ hP))
  · -- begin_bolus:  started -> ready
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.begin_bolus o t → («scan/P» e) t := fun t h => h.2
    exact fun hP => he ▸ «tri:begin_bolus» e eff hs (hc (hpre _ hP))
  · -- rate_changed:  started -> ready
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- stall:  authenticated -> timed_out
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.stall o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:stall» e eff hs (hc (hpre _ hP))
  · -- displayed:  timed_out -> ready
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.displayed o t → («start_.2/W» e) t := fun t h => («displayed.1.1» _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:displayed» e eff hs (hc (hpre _ hP))
  · -- no_badge:  scanning -> ready
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.no_badge o t → («start_.2/W» e) t := fun t h => («no_badge.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:no_badge» e eff hs (hc (hpre _ hP))
  · -- no_answer:  authenticating -> ready
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.no_answer o t → («start_.2/W» e) t := fun t h => («no_answer.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:no_answer» e eff hs (hc (hpre _ hP))
  · -- stop_scanning:  scanning -> ready
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.stop_scanning o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:stop_scanning» e eff hs (hc (hpre _ hP))
  · -- stop_authenticating:  authenticating -> ready
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.stop_authenticating o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:stop_authenticating» e eff hs (hc (hpre _ hP))
  · -- stop_authenticated:  authenticated -> ready
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.stop_authenticated o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:stop_authenticated» e eff hs (hc (hpre _ hP))

open CBA_2.Clinician_Bolus_Authorizer.i in
/-- Clinician_Bolus_Authorizer.i's verification conditions hold. -/
theorem vcs (e : Env) : VCs (machine e) where
  transition τ o a hp := vc_transition e τ o a hp
  invariant s hs t hM := by
    cases s
    · exact hs.elim
    · trivial
    · exact hs.elim
    · trivial
    · trivial
    · trivial
    · exact hs.elim
    · trivial
  serban s hs t hM := by
    cases s
    · exact ⟨.begin, rfl, fun _ => trivial⟩
    · exact hs.elim
    · have h : («requested/serban» e) t := (requested_serban _ _ _ _ _ _ _ _ (e.assume t))
      rcases h with h | h
      · exact ⟨.scan, rfl, fun _ => h⟩
      · exact ⟨.not_basal, rfl, fun _ => h⟩
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · have h : («requested/serban» e) t := (started_serban _ _ _ _ _ _ _ _ (e.assume t))
      rcases h with h | h
      · exact ⟨.begin_bolus, rfl, fun _ => h⟩
      · exact ⟨.rate_changed, rfl, fun _ => h⟩
    · exact hs.elim

/-- **Clinician_Bolus_Authorizer.i is correct.**  Every run of its state machine (`PO.Run`) that starts in `powerOn`
with its assertion true is correct (`PO.Correct`). -/
theorem CBA_correct (e : Env) {n : ℕ} (r : Run (machine e) n)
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

open CBA_2.Clinician_Bolus_Authorizer.i in
/-- Whenever `scan` is taken, its send `scan.2` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:scan.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.scan) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CBA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.scan (r.stateOcc i) t → («scan/P» e) t := fun t h => h.2
  exact «out:scan.2@scan» e eff hs (hc (hpre _ hP))

open CBA_2.Clinician_Bolus_Authorizer.i in
/-- Whenever `scan` is taken, its send `scan.3` via `do_scan` is performed, (`do_scan` has no guaranty). -/
theorem «sends:scan.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.scan) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CBA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.scan (r.stateOcc i) t → («scan/P» e) t := fun t h => h.2
  exact «out:scan.3@scan» e eff hs (hc (hpre _ hP))

open CBA_2.Clinician_Bolus_Authorizer.i in
/-- Whenever `scanned` is taken, its send `scanned.2` via `authenticate_clinician` is performed, (`authenticate_clinician` has no guaranty). -/
theorem «sends:scanned.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.scanned) :
    ∃ snd : Occurrence, Occurs e.authenticate_clinician (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CBA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.scanned (r.stateOcc i) t → («scanned.1/Q» e) t := fun t h => («scanned.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:scanned.2@scanned» e eff hs (hc (hpre _ hP))

open CBA_2.Clinician_Bolus_Authorizer.i in
/-- Whenever `pass` is taken, its send `pass.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:pass.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.pass) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CBA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.pass (r.stateOcc i) t → («pass.1/Q» e) t := fun t h => («pass.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:pass.3@pass» e eff hs (hc (hpre _ hP))

open CBA_2.Clinician_Bolus_Authorizer.i in
/-- Whenever `fail` is taken, its send `fail.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:fail.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.fail) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CBA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.fail (r.stateOcc i) t → («fail.1/Q» e) t := fun t h => («fail.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:fail.3@fail» e eff hs (hc (hpre _ hP))

open CBA_2.Clinician_Bolus_Authorizer.i in
/-- Whenever `start_` is taken, its send `start_.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:start_.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.start_) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CBA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.start_ (r.stateOcc i) t → («start_.1/Q» e) t := fun t h => («start_.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:start_.3@start_» e eff hs (hc (hpre _ hP))

open CBA_2.Clinician_Bolus_Authorizer.i in
/-- Whenever `begin_bolus` is taken, its send `begin_bolus.1` via `clinician_request_bolus` is performed, (`clinician_request_bolus` has no guaranty). -/
theorem «sends:begin_bolus.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.begin_bolus) :
    ∃ snd : Occurrence, Occurs e.clinician_request_bolus (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CBA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.begin_bolus (r.stateOcc i) t → («scan/P» e) t := fun t h => h.2
  exact «out:begin_bolus.1@begin_bolus» e eff hs (hc (hpre _ hP))

open CBA_2.Clinician_Bolus_Authorizer.i in
/-- Whenever `displayed` is taken, its send `displayed.2` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:displayed.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.displayed) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CBA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.displayed (r.stateOcc i) t → («start_.2/W» e) t := fun t h => («displayed.1.1» _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:displayed.2@displayed» e eff hs (hc (hpre _ hP))

open CBA_2.Clinician_Bolus_Authorizer.i in
/-- Whenever `no_badge` is taken, its send `no_badge.2` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:no_badge.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.no_badge) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CBA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.no_badge (r.stateOcc i) t → («start_.2/W» e) t := fun t h => («no_badge.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:no_badge.2@no_badge» e eff hs (hc (hpre _ hP))

open CBA_2.Clinician_Bolus_Authorizer.i in
/-- Whenever `no_answer` is taken, its send `no_answer.2` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:no_answer.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.no_answer) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CBA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.no_answer (r.stateOcc i) t → («start_.2/W» e) t := fun t h => («no_answer.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:no_answer.2@no_answer» e eff hs (hc (hpre _ hP))

end CBA
