import PO
import CRA_2
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-!
# CRA:  Clinician_Reauthenticator.i is correct

Written by the SFS Proof Assistant's `Correct.py` from `CRA_0.po` .. `CRA_2.po`, its obligations
proved in `CRA_2.lean`:  regenerate it, rather than edit it, when they change.

- `machine`:  Clinician_Reauthenticator.i's state machine as `PO.Machine` sees it:  6 states, 5 of them complete,
  and 9 transitions;
- `vc_transition`:  each transition's VC from its obligations, each rule of its reduction one of
  `PO`'s or `SFS`'s soundness lemmas, the semantics of each action of its effect what the
  transition's performance does (`performs`);  what its precondition gives is taken at the
  dispatch, where its `NoneSince` holds, and only that is carried into the effect;
- `vcs`:  with each complete state's invariant VC and each Serban's theorem;
- `CRA_correct`:  every run of it that starts in `powerOn` is correct (`PO.machine_correct`).

Each condition is the term `cond%` elaborates its formula to, read back from Lean, so that
`po_apply` unifies it with the obligations' theorems.
-/

namespace CRA

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Clinician_Reauthenticator.i's features, as its obligations bind them, and its assumptions (VCgen's, every
obligation's `A`), which hold at every instant. -/
structure Env where
  long_pause : Occurrence
  LONG_PAUSE : KerML.Root.Element
  iPCA_Assertions : Occurrence
  incomingBuffer : KerML.Root.Element
  elements : KerML.Root.Element
  do_scan : Occurrence
  scan_done : Occurrence
  authenticate_clinician : Occurrence
  authentication_pass : Occurrence
  authentication_fail : Occurrence
  itm : KerML.Root.Element
  value : KerML.Root.Element
  display_message : Occurrence
  assume : ∀ condNow : Time,
    (interpAt (Assert.DSLCond.toCond long_pause) condNow → Assert.DSLEq.eq (Get iPCA_Assertions
    LONG_PAUSE condNow) trueItem)

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `pause`'s condition (its source's occurrence `o`). -/
def X_pause (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) condNow)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements condNow))) (∀
    u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.long_pause) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.long_pause
    e.incomingBuffer e.elements u))))

/-- `ask`'s condition (its source's occurrence `o`). -/
def X_ask (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.long_pause} (3.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o) condNow,
    Assert.DSLNot.neg (TimedOut {e.long_pause} (3.0 : ℝ) u))

/-- `scanned`'s condition (its source's occurrence `o`). -/
def X_scanned (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.scan_done) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.scan_done e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.scan_done) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.scan_done
    e.incomingBuffer e.elements u))) (TimedOut {e.do_scan} (60.0 : ℝ) u)))

/-- `check_scanner`'s condition (its source's occurrence `o`). -/
def X_check_scanner (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.do_scan} (60.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o) condNow,
    Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.scan_done) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.scan_done e.incomingBuffer
    e.elements u))) (TimedOut {e.do_scan} (60.0 : ℝ) u)))

/-- `pass`'s condition (its source's occurrence `o`). -/
def X_pass (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer e.elements
    u))) (TimedOut {e.authenticate_clinician} (180.0 : ℝ) u))))

/-- `fail`'s condition (its source's occurrence `o`). -/
def X_fail (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.authentication_pass e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.authentication_fail)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.authentication_fail e.incomingBuffer e.elements
    u))) (TimedOut {e.authenticate_clinician} (180.0 : ℝ) u))))

/-- `ask_again`'s condition (its source's occurrence `o`). -/
def X_ask_again (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.authentication_fail} (3.0 : ℝ) condNow) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (TimedOut {e.authentication_fail} (3.0 : ℝ) u))

/-- `no_answer`'s condition (its source's occurrence `o`). -/
def X_no_answer (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (TimedOut {e.authenticate_clinician} (180.0 : ℝ) condNow) (∀ u ∈ Set.Ico
    (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.authentication_pass) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.authentication_pass e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.authentication_fail) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.authentication_fail e.incomingBuffer e.elements u))) (TimedOut
    {e.authenticate_clinician} (180.0 : ℝ) u))))

/-- `pause.1/Q`:  << long_pause@now >> -/
def «pause.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.long_pause) condNow

/-- `pause.2/Q`:  << I[[display_message::itm::value,now]] = Message::Inactivity_Timeout >> -/
def «pause.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "Inactivity_Timeout")

/-- `pause.2/W`:  << (Message::Inactivity_Timeout) = Message::Inactivity_Timeout >> -/
def «pause.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Inactivity_Timeout") (enumItem "Message"
    "Inactivity_Timeout")

/-- `ask.1/W`:  << (Message::Scan_Badge) = Message::Scan_Badge >> -/
def «ask.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Scan_Badge") (enumItem "Message" "Scan_Badge")

/-- `ask.1/Q`:  << I[[display_message::itm::value,now]] = Message::Scan_Badge >> -/
def «ask.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "Scan_Badge")

/-- `scanned.1/Q`:  << scan_done@now >> -/
def «scanned.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.scan_done) condNow

/-- `check_scanner.1/W`:  << (Message::Scan_Badge_Or_Check_Scanner) = Message::Scan_Badge_Or_Check_Scanner >> -/
def «check_scanner.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (enumItem "Message" "Scan_Badge_Or_Check_Scanner") (enumItem "Message"
    "Scan_Badge_Or_Check_Scanner")

/-- `check_scanner.1/Q`:  << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >> -/
def «check_scanner.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.display_message e.itm e.value condNow) (enumItem "Message"
    "Scan_Badge_Or_Check_Scanner")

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

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `pause.1`:  `accept AadlEvent via long_pause` does. -/
def «sem:pause.1» (e : Env) (a : Occurrence) : Prop :=
  ((«pause.1/Q» e) (birth a) → («pause.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pause.2`:  `assign display_message.itm.value := iPCA_Types::Message::Inactivity_Timeout` does. -/
def «sem:pause.2» (e : Env) (a : Occurrence) : Prop :=
  ((«pause.2/W» e) (birth a) → («pause.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `pause.3`:  `send display_message.itm via display_message` does. -/
def «sem:pause.3» (e : Env) (a : Occurrence) : Prop :=
  ((«pause.2/Q» e) (birth a) → («pause.2/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `pause`:  `first start; then accept AadlEvent via long_pause { @Assert{k=AssertKind::post; ` does. -/
def «sem:pause» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («pause.1/Q» e) a a1 ∧ Carry («pause.1/Q» e) a1 a2 ∧ Carry («pause.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:pause.1» e a1 ∧ «sem:pause.2» e a2 ∧ «sem:pause.3» e a3

/-- What a performance `a` of `ask.1`:  `assign display_message.itm.value := iPCA_Types::Message::Scan_Badge` does. -/
def «sem:ask.1» (e : Env) (a : Occurrence) : Prop :=
  ((«ask.1/W» e) (birth a) → («ask.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `ask.2`:  `send display_message.itm via display_message` does. -/
def «sem:ask.2» (e : Env) (a : Occurrence) : Prop :=
  ((«ask.1/Q» e) (birth a) → («ask.1/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `ask.3`:  `send new AadlEvent() via do_scan` does. -/
def «sem:ask.3» (e : Env) (a : Occurrence) : Prop :=
  ((«ask.1/Q» e) (birth a) → («ask.1/Q» e) (effectiveEnd a)) ∧ Occurs e.do_scan (effectiveEnd a)

/-- What a performance `a` of `ask`:  `first start; then assign display_message.itm.value := iPCA_Types::Message::Scan_` does. -/
def «sem:ask» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («ask.1/W» e) a a1 ∧ Carry («ask.1/Q» e) a1 a2 ∧ Carry («ask.1/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:ask.1» e a1 ∧ «sem:ask.2» e a2 ∧ «sem:ask.3» e a3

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

/-- What a performance `a` of `check_scanner.1`:  `assign display_message.itm.value := iPCA_Types::Message::Scan_Badge_Or_Check_Sca` does. -/
def «sem:check_scanner.1» (e : Env) (a : Occurrence) : Prop :=
  ((«check_scanner.1/W» e) (birth a) → («check_scanner.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `check_scanner.2`:  `send display_message.itm via display_message` does. -/
def «sem:check_scanner.2» (e : Env) (a : Occurrence) : Prop :=
  ((«check_scanner.1/Q» e) (birth a) → («check_scanner.1/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `check_scanner.3`:  `send new AadlEvent() via do_scan` does. -/
def «sem:check_scanner.3» (e : Env) (a : Occurrence) : Prop :=
  ((«check_scanner.1/Q» e) (birth a) → («check_scanner.1/Q» e) (effectiveEnd a)) ∧ Occurs e.do_scan (effectiveEnd a)

/-- What a performance `a` of `check_scanner`:  `first start; then assign display_message.itm.value := iPCA_Types::Message::Scan_` does. -/
def «sem:check_scanner» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («check_scanner.1/W» e) a a1 ∧ Carry («check_scanner.1/Q» e) a1 a2 ∧ Carry («check_scanner.1/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:check_scanner.1» e a1 ∧ «sem:check_scanner.2» e a2 ∧ «sem:check_scanner.3» e a3

/-- What a performance `a` of `pass`:  `first start; then accept AadlEvent via authentication_pass; then done;` does. -/
def «sem:pass» (e : Env) (a : Occurrence) : Prop :=
  True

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

/-- What a performance `a` of `ask_again.1`:  `assign display_message.itm.value := iPCA_Types::Message::Scan_Badge` does. -/
def «sem:ask_again.1» (e : Env) (a : Occurrence) : Prop :=
  ((«ask.1/W» e) (birth a) → («ask.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `ask_again.2`:  `send display_message.itm via display_message` does. -/
def «sem:ask_again.2» (e : Env) (a : Occurrence) : Prop :=
  ((«ask.1/Q» e) (birth a) → («ask.1/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `ask_again.3`:  `send new AadlEvent() via do_scan` does. -/
def «sem:ask_again.3» (e : Env) (a : Occurrence) : Prop :=
  ((«ask.1/Q» e) (birth a) → («ask.1/Q» e) (effectiveEnd a)) ∧ Occurs e.do_scan (effectiveEnd a)

/-- What a performance `a` of `ask_again`:  `first start; then assign display_message.itm.value := iPCA_Types::Message::Scan_` does. -/
def «sem:ask_again» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («ask.1/W» e) a a1 ∧ Carry («ask.1/Q» e) a1 a2 ∧ Carry («ask.1/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:ask_again.1» e a1 ∧ «sem:ask_again.2» e a2 ∧ «sem:ask_again.3» e a3

/-- What a performance `a` of `no_answer.1`:  `assign display_message.itm.value := iPCA_Types::Message::Scan_Badge` does. -/
def «sem:no_answer.1» (e : Env) (a : Occurrence) : Prop :=
  ((«ask.1/W» e) (birth a) → («ask.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `no_answer.2`:  `send display_message.itm via display_message` does. -/
def «sem:no_answer.2» (e : Env) (a : Occurrence) : Prop :=
  ((«ask.1/Q» e) (birth a) → («ask.1/Q» e) (effectiveEnd a)) ∧ Occurs e.display_message (effectiveEnd a)

/-- What a performance `a` of `no_answer.3`:  `send new AadlEvent() via do_scan` does. -/
def «sem:no_answer.3» (e : Env) (a : Occurrence) : Prop :=
  ((«ask.1/Q» e) (birth a) → («ask.1/Q» e) (effectiveEnd a)) ∧ Occurs e.do_scan (effectiveEnd a)

/-- What a performance `a` of `no_answer`:  `first start; then assign display_message.itm.value := iPCA_Types::Message::Scan_` does. -/
def «sem:no_answer» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («ask.1/W» e) a a1 ∧ Carry («ask.1/Q» e) a1 a2 ∧ Carry («ask.1/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:no_answer.1» e a1 ∧ «sem:no_answer.2» e a2 ∧ «sem:no_answer.3» e a3

open CRA_2.Clinician_Reauthenticator.i in
section
theorem «tri:pause.1» (e : Env) (a : Occurrence) (h : «sem:pause.1» e a) :
    Triple («pause.1/Q» e) a («pause.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:pause.2» (e : Env) (a : Occurrence) (h : «sem:pause.2» e a) :
    Triple («pause.1/Q» e) a («pause.2/Q» e) :=
  reduce_assignment h (fun t h => («pause.2.1» _ _ _ _ (e.assume t) h))

theorem «tri:pause.3» (e : Env) (a : Occurrence) (h : «sem:pause.3» e a) :
    Triple («pause.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:pause» (e : Env) (a : Occurrence) (h : «sem:pause» e a) :
    Triple («pause.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:ask.1» (e : Env) (a : Occurrence) (h : «sem:ask.1» e a) :
    Triple («ask.1/W» e) a («ask.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:ask.2» (e : Env) (a : Occurrence) (h : «sem:ask.2» e a) :
    Triple («ask.1/Q» e) a («ask.1/Q» e) :=
  (reduce_send_event_port (M := («ask.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («ask.2.1» _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:ask.3» (e : Env) (a : Occurrence) (h : «sem:ask.3» e a) :
    Triple («ask.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:ask» (e : Env) (a : Occurrence) (h : «sem:ask» e a) :
    Triple («ask.1/W» e) a (fun _ => True) :=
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

theorem «tri:check_scanner.1» (e : Env) (a : Occurrence) (h : «sem:check_scanner.1» e a) :
    Triple («check_scanner.1/W» e) a («check_scanner.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:check_scanner.2» (e : Env) (a : Occurrence) (h : «sem:check_scanner.2» e a) :
    Triple («check_scanner.1/Q» e) a («check_scanner.1/Q» e) :=
  (reduce_send_event_port (M := («check_scanner.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («check_scanner.2.1» _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:check_scanner.3» (e : Env) (a : Occurrence) (h : «sem:check_scanner.3» e a) :
    Triple («check_scanner.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:check_scanner» (e : Env) (a : Occurrence) (h : «sem:check_scanner» e a) :
    Triple («check_scanner.1/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:pass» (e : Env) (a : Occurrence) (h : «sem:pass» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:fail.1» (e : Env) (a : Occurrence) (h : «sem:fail.1» e a) :
    Triple («fail.1/Q» e) a («fail.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:fail.2» (e : Env) (a : Occurrence) (h : «sem:fail.2» e a) :
    Triple («fail.1/Q» e) a («fail.2/Q» e) :=
  reduce_assignment h (fun t h => («fail.2.1» _ _ _ _ _ (e.assume t) h))

theorem «tri:fail.3» (e : Env) (a : Occurrence) (h : «sem:fail.3» e a) :
    Triple («fail.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:fail» (e : Env) (a : Occurrence) (h : «sem:fail» e a) :
    Triple («fail.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:ask_again.1» (e : Env) (a : Occurrence) (h : «sem:ask_again.1» e a) :
    Triple («ask.1/W» e) a («ask.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:ask_again.2» (e : Env) (a : Occurrence) (h : «sem:ask_again.2» e a) :
    Triple («ask.1/Q» e) a («ask.1/Q» e) :=
  (reduce_send_event_port (M := («ask.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («ask_again.2.1» _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:ask_again.3» (e : Env) (a : Occurrence) (h : «sem:ask_again.3» e a) :
    Triple («ask.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:ask_again» (e : Env) (a : Occurrence) (h : «sem:ask_again» e a) :
    Triple («ask.1/W» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:no_answer.1» (e : Env) (a : Occurrence) (h : «sem:no_answer.1» e a) :
    Triple («ask.1/W» e) a («ask.1/Q» e) :=
  reduce_assignment h (fun _ h => h)

theorem «tri:no_answer.2» (e : Env) (a : Occurrence) (h : «sem:no_answer.2» e a) :
    Triple («ask.1/Q» e) a («ask.1/Q» e) :=
  (reduce_send_event_port (M := («ask.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («no_answer.2.1» _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:no_answer.3» (e : Env) (a : Occurrence) (h : «sem:no_answer.3» e a) :
    Triple («ask.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:no_answer» (e : Env) (a : Occurrence) (h : «sem:no_answer» e a) :
    Triple («ask.1/W» e) a (fun _ => True) :=
  fun _ => trivial

/-! ### Reaching each send:  a performance of each node above it, its P true when it starts,
sends, with the port's guaranty true when the send starts -/

theorem «out:pause.3@pause.3» (e : Env) (a : Occurrence) (h : «sem:pause.3» e a) (hP : («pause.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:pause.3@pause» (e : Env) (a : Occurrence) (h : «sem:pause» e a) (hP : («pause.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:pause.1» e a1 hs1 p1)
     have p3 := hc2 («tri:pause.2» e a2 hs2 p2)
     exact «out:pause.3@pause.3» e a3 hs3 p3

theorem «out:ask.2@ask.2» (e : Env) (a : Occurrence) (h : «sem:ask.2» e a) (hP : («ask.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:ask.2@ask» (e : Env) (a : Occurrence) (h : «sem:ask» e a) (hP : («ask.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:ask.1» e a1 hs1 p1)
     exact «out:ask.2@ask.2» e a2 hs2 p2

theorem «out:ask.3@ask.3» (e : Env) (a : Occurrence) (h : «sem:ask.3» e a) (hP : («ask.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:ask.3@ask» (e : Env) (a : Occurrence) (h : «sem:ask» e a) (hP : («ask.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:ask.1» e a1 hs1 p1)
     have p3 := hc2 («tri:ask.2» e a2 hs2 p2)
     exact «out:ask.3@ask.3» e a3 hs3 p3

theorem «out:scanned.2@scanned.2» (e : Env) (a : Occurrence) (h : «sem:scanned.2» e a) (hP : («scanned.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.authenticate_clinician (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:scanned.2@scanned» (e : Env) (a : Occurrence) (h : «sem:scanned» e a) (hP : («scanned.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.authenticate_clinician (effectiveEnd snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:scanned.1» e a1 hs1 p1)
     exact «out:scanned.2@scanned.2» e a2 hs2 p2

theorem «out:check_scanner.2@check_scanner.2» (e : Env) (a : Occurrence) (h : «sem:check_scanner.2» e a) (hP : («check_scanner.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:check_scanner.2@check_scanner» (e : Env) (a : Occurrence) (h : «sem:check_scanner» e a) (hP : («check_scanner.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:check_scanner.1» e a1 hs1 p1)
     exact «out:check_scanner.2@check_scanner.2» e a2 hs2 p2

theorem «out:check_scanner.3@check_scanner.3» (e : Env) (a : Occurrence) (h : «sem:check_scanner.3» e a) (hP : («check_scanner.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:check_scanner.3@check_scanner» (e : Env) (a : Occurrence) (h : «sem:check_scanner» e a) (hP : («check_scanner.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:check_scanner.1» e a1 hs1 p1)
     have p3 := hc2 («tri:check_scanner.2» e a2 hs2 p2)
     exact «out:check_scanner.3@check_scanner.3» e a3 hs3 p3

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

theorem «out:ask_again.2@ask_again.2» (e : Env) (a : Occurrence) (h : «sem:ask_again.2» e a) (hP : («ask.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:ask_again.2@ask_again» (e : Env) (a : Occurrence) (h : «sem:ask_again» e a) (hP : («ask.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:ask_again.1» e a1 hs1 p1)
     exact «out:ask_again.2@ask_again.2» e a2 hs2 p2

theorem «out:ask_again.3@ask_again.3» (e : Env) (a : Occurrence) (h : «sem:ask_again.3» e a) (hP : («ask.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:ask_again.3@ask_again» (e : Env) (a : Occurrence) (h : «sem:ask_again» e a) (hP : («ask.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:ask_again.1» e a1 hs1 p1)
     have p3 := hc2 («tri:ask_again.2» e a2 hs2 p2)
     exact «out:ask_again.3@ask_again.3» e a3 hs3 p3

theorem «out:no_answer.2@no_answer.2» (e : Env) (a : Occurrence) (h : «sem:no_answer.2» e a) (hP : («ask.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:no_answer.2@no_answer» (e : Env) (a : Occurrence) (h : «sem:no_answer» e a) (hP : («ask.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:no_answer.1» e a1 hs1 p1)
     exact «out:no_answer.2@no_answer.2» e a2 hs2 p2

theorem «out:no_answer.3@no_answer.3» (e : Env) (a : Occurrence) (h : «sem:no_answer.3» e a) (hP : («ask.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:no_answer.3@no_answer» (e : Env) (a : Occurrence) (h : «sem:no_answer» e a) (hP : («ask.1/W» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:no_answer.1» e a1 hs1 p1)
     have p3 := hc2 («tri:no_answer.2» e a2 hs2 p2)
     exact «out:no_answer.3@no_answer.3» e a3 hs3 p3

end

/-! ## Its state machine -/

inductive State | powerOn | ready | timed_out | scanning | authenticating | refused

inductive Trans
  | begin
  | pause
  | ask
  | scanned
  | check_scanner
  | pass
  | fail
  | ask_again
  | no_answer

def assertion (e : Env) : State → Condition
  | .powerOn => (fun _ => True)
  | .ready => (fun _ => True)
  | .timed_out => (fun _ => True)
  | .scanning => (fun _ => True)
  | .authenticating => (fun _ => True)
  | .refused => (fun _ => True)

def source : Trans → State
  | .begin => .powerOn
  | .pause => .ready
  | .ask => .timed_out
  | .scanned => .scanning
  | .check_scanner => .scanning
  | .pass => .authenticating
  | .fail => .authenticating
  | .ask_again => .refused
  | .no_answer => .authenticating

def target : Trans → State
  | .begin => .ready
  | .pause => .timed_out
  | .ask => .scanning
  | .scanned => .authenticating
  | .check_scanner => .scanning
  | .pass => .ready
  | .fail => .refused
  | .ask_again => .scanning
  | .no_answer => .scanning

def condition (e : Env) : Trans → Occurrence → Condition
  | .begin, _ => (fun _ => True)
  | .pause, o => (X_pause e o)
  | .ask, o => (X_ask e o)
  | .scanned, o => (X_scanned e o)
  | .check_scanner, o => (X_check_scanner e o)
  | .pass, o => (X_pass e o)
  | .fail, o => (X_fail e o)
  | .ask_again, o => (X_ask_again e o)
  | .no_answer, o => (X_no_answer e o)

def complete : State → Prop
  | .powerOn => False
  | .ready => True
  | .timed_out => True
  | .scanning => True
  | .authenticating => True
  | .refused => True

def execution : State → Prop
  | .powerOn => True
  | .ready => False
  | .timed_out => False
  | .scanning => False
  | .authenticating => False
  | .refused => False

/-- What a performance `a` of each transition does:  its effect `eff`, what its precondition
gives at the dispatch carried to `eff`'s start, and what each of `eff`'s actions does. -/
def performs (e : Env) : Trans → Occurrence → Occurrence → Prop
  | .begin, _, _ => True
  | .pause, _, a => ∃ eff : Occurrence, CarryTest («pause.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:pause» e eff
  | .ask, _, a => ∃ eff : Occurrence, CarryTest («ask.1/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:ask» e eff
  | .scanned, _, a => ∃ eff : Occurrence, CarryTest («scanned.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:scanned» e eff
  | .check_scanner, _, a => ∃ eff : Occurrence, CarryTest («check_scanner.1/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:check_scanner» e eff
  | .pass, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:pass» e eff
  | .fail, _, a => ∃ eff : Occurrence, CarryTest («fail.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:fail» e eff
  | .ask_again, _, a => ∃ eff : Occurrence, CarryTest («ask.1/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:ask_again» e eff
  | .no_answer, _, a => ∃ eff : Occurrence, CarryTest («ask.1/W» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:no_answer» e eff

/-- Clinician_Reauthenticator.i's state machine as `PO.Machine` sees it. -/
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

open CRA_2.Clinician_Reauthenticator.i in
theorem vc_transition (e : Env) (τ : Trans) (o a : Occurrence) (hp : performs e τ o a) :
    Triple ((machine e).pre τ o) a (assertion e (target τ)) := by
  cases τ
  · -- begin:  powerOn -> ready
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- pause:  ready -> timed_out
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.pause o t → («pause.1/Q» e) t := fun t h => («pause.1.1» _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:pause» e eff hs (hc (hpre _ hP))
  · -- ask:  timed_out -> scanning
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.ask o t → («ask.1/W» e) t := fun t h => («ask.1.1» _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:ask» e eff hs (hc (hpre _ hP))
  · -- scanned:  scanning -> authenticating
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.scanned o t → («scanned.1/Q» e) t := fun t h => («scanned.1.1» _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:scanned» e eff hs (hc (hpre _ hP))
  · -- check_scanner:  scanning -> scanning
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.check_scanner o t → («check_scanner.1/W» e) t := fun t h => («check_scanner.1.1» _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:check_scanner» e eff hs (hc (hpre _ hP))
  · -- pass:  authenticating -> ready
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.pass o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:pass» e eff hs (hc (hpre _ hP))
  · -- fail:  authenticating -> refused
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.fail o t → («fail.1/Q» e) t := fun t h => («fail.1.1» _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:fail» e eff hs (hc (hpre _ hP))
  · -- ask_again:  refused -> scanning
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.ask_again o t → («ask.1/W» e) t := fun t h => («ask_again.1.1» _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:ask_again» e eff hs (hc (hpre _ hP))
  · -- no_answer:  authenticating -> scanning
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.no_answer o t → («ask.1/W» e) t := fun t h => («no_answer.1.1» _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:no_answer» e eff hs (hc (hpre _ hP))

open CRA_2.Clinician_Reauthenticator.i in
/-- Clinician_Reauthenticator.i's verification conditions hold. -/
theorem vcs (e : Env) : VCs (machine e) where
  transition τ o a hp := vc_transition e τ o a hp
  invariant s hs t hM := by
    cases s
    · exact hs.elim
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
  serban s hs t hM := by
    cases s
    · exact ⟨.begin, rfl, fun _ => trivial⟩
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim

/-- **Clinician_Reauthenticator.i is correct.**  Every run of its state machine (`PO.Run`) that starts in `powerOn`
with its assertion true is correct (`PO.Correct`). -/
theorem CRA_correct (e : Env) {n : ℕ} (r : Run (machine e) n)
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

open CRA_2.Clinician_Reauthenticator.i in
/-- Whenever `pause` is taken, its send `pause.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:pause.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.pause) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CRA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.pause (r.stateOcc i) t → («pause.1/Q» e) t := fun t h => («pause.1.1» _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:pause.3@pause» e eff hs (hc (hpre _ hP))

open CRA_2.Clinician_Reauthenticator.i in
/-- Whenever `ask` is taken, its send `ask.2` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:ask.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.ask) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CRA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.ask (r.stateOcc i) t → («ask.1/W» e) t := fun t h => («ask.1.1» _ _ _ _ _ (e.assume t) h.2)
  exact «out:ask.2@ask» e eff hs (hc (hpre _ hP))

open CRA_2.Clinician_Reauthenticator.i in
/-- Whenever `ask` is taken, its send `ask.3` via `do_scan` is performed, (`do_scan` has no guaranty). -/
theorem «sends:ask.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.ask) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CRA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.ask (r.stateOcc i) t → («ask.1/W» e) t := fun t h => («ask.1.1» _ _ _ _ _ (e.assume t) h.2)
  exact «out:ask.3@ask» e eff hs (hc (hpre _ hP))

open CRA_2.Clinician_Reauthenticator.i in
/-- Whenever `scanned` is taken, its send `scanned.2` via `authenticate_clinician` is performed, (`authenticate_clinician` has no guaranty). -/
theorem «sends:scanned.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.scanned) :
    ∃ snd : Occurrence, Occurs e.authenticate_clinician (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CRA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.scanned (r.stateOcc i) t → («scanned.1/Q» e) t := fun t h => («scanned.1.1» _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:scanned.2@scanned» e eff hs (hc (hpre _ hP))

open CRA_2.Clinician_Reauthenticator.i in
/-- Whenever `check_scanner` is taken, its send `check_scanner.2` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:check_scanner.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.check_scanner) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CRA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.check_scanner (r.stateOcc i) t → («check_scanner.1/W» e) t := fun t h => («check_scanner.1.1» _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:check_scanner.2@check_scanner» e eff hs (hc (hpre _ hP))

open CRA_2.Clinician_Reauthenticator.i in
/-- Whenever `check_scanner` is taken, its send `check_scanner.3` via `do_scan` is performed, (`do_scan` has no guaranty). -/
theorem «sends:check_scanner.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.check_scanner) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CRA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.check_scanner (r.stateOcc i) t → («check_scanner.1/W» e) t := fun t h => («check_scanner.1.1» _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:check_scanner.3@check_scanner» e eff hs (hc (hpre _ hP))

open CRA_2.Clinician_Reauthenticator.i in
/-- Whenever `fail` is taken, its send `fail.3` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:fail.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.fail) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CRA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.fail (r.stateOcc i) t → («fail.1/Q» e) t := fun t h => («fail.1.1» _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:fail.3@fail» e eff hs (hc (hpre _ hP))

open CRA_2.Clinician_Reauthenticator.i in
/-- Whenever `ask_again` is taken, its send `ask_again.2` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:ask_again.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.ask_again) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CRA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.ask_again (r.stateOcc i) t → («ask.1/W» e) t := fun t h => («ask_again.1.1» _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:ask_again.2@ask_again» e eff hs (hc (hpre _ hP))

open CRA_2.Clinician_Reauthenticator.i in
/-- Whenever `ask_again` is taken, its send `ask_again.3` via `do_scan` is performed, (`do_scan` has no guaranty). -/
theorem «sends:ask_again.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.ask_again) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CRA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.ask_again (r.stateOcc i) t → («ask.1/W» e) t := fun t h => («ask_again.1.1» _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:ask_again.3@ask_again» e eff hs (hc (hpre _ hP))

open CRA_2.Clinician_Reauthenticator.i in
/-- Whenever `no_answer` is taken, its send `no_answer.2` via `display_message` is performed, (`display_message` has no guaranty). -/
theorem «sends:no_answer.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.no_answer) :
    ∃ snd : Occurrence, Occurs e.display_message (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CRA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.no_answer (r.stateOcc i) t → («ask.1/W» e) t := fun t h => («no_answer.1.1» _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:no_answer.2@no_answer» e eff hs (hc (hpre _ hP))

open CRA_2.Clinician_Reauthenticator.i in
/-- Whenever `no_answer` is taken, its send `no_answer.3` via `do_scan` is performed, (`do_scan` has no guaranty). -/
theorem «sends:no_answer.3» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.no_answer) :
    ∃ snd : Occurrence, Occurs e.do_scan (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (CRA_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.no_answer (r.stateOcc i) t → («ask.1/W» e) t := fun t h => («no_answer.1.1» _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:no_answer.3@no_answer» e eff hs (hc (hpre _ hP))

end CRA
