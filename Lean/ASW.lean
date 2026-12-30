import PO
import ASW_2
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-!
# ASW:  Alert_Sequence_Watcher.i is correct

Written by the SFS Proof Assistant's `Correct.py` from `ASW_0.po` .. `ASW_2.po`, its obligations
proved in `ASW_2.lean`:  regenerate it, rather than edit it, when they change.

- `machine`:  Alert_Sequence_Watcher.i's state machine as `PO.Machine` sees it:  11 states, 4 of them complete,
  and 20 transitions;
- `vc_transition`:  each transition's VC from its obligations, each rule of its reduction one of
  `PO`'s or `SFS`'s soundness lemmas, the semantics of each action of its effect what the
  transition's performance does (`performs`);  what its precondition gives is taken at the
  dispatch, where its `NoneSince` holds, and only that is carried into the effect;
- `vcs`:  with each complete state's invariant VC and each Serban's theorem;
- `ASW_correct`:  every run of it that starts in `powerOn` is correct (`PO.machine_correct`).

Each condition is the term `cond%` elaborates its formula to, read back from Lean, so that
`po_apply` unifies it with the obligations' theorems.
-/

namespace ASW

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Alert_Sequence_Watcher.i's features, as its obligations bind them, and its assumptions (VCgen's, every
obligation's `A`), which hold at every instant. -/
structure Env where
  alarm : Occurrence
  warning : Occurrence
  one_before : KerML.Root.Element
  Alert_Sequence_Watcher : Occurrence
  FIRST_OF_THREE : KerML.Root.Element
  iPCA_Assertions : Occurrence
  Alert_Sequence_Period_s : KerML.Root.Element
  iPCA_Properties : Occurrence
  incomingBuffer : KerML.Root.Element
  elements : KerML.Root.Element
  stop_button_pressed : Occurrence
  start_button_pressed : Occurrence
  itm : KerML.Root.Element
  value : KerML.Root.Element
  latest : KerML.Root.Element
  alert_stop_start : Occurrence
  assume : ∀ condNow : Time,
    Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (Get Alert_Sequence_Watcher one_before condNow))
    (realOf (Get iPCA_Assertions FIRST_OF_THREE condNow))) (Assert.DSLEq.eq (realOf (Get
    iPCA_Properties Alert_Sequence_Period_s condNow)) (600.0 : ℝ))

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `alarm_issued`s guard. -/
def X_alarm_issued (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLEq.eq (GetIn e.alarm e.itm e.value condNow) (enumItem "AlarmType"
    "No_Alarm"))

/-- `alarm_cleared`s guard. -/
def X_alarm_cleared (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.alarm e.itm e.value condNow) (enumItem "AlarmType" "No_Alarm")

/-- `warning_issued`s guard. -/
def X_warning_issued (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLEq.eq (GetIn e.warning e.itm e.value condNow) (enumItem
    "WarningType" "No_Warning"))

/-- `warning_cleared`s guard. -/
def X_warning_cleared (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.warning e.itm e.value condNow) (enumItem "WarningType" "No_Warning")

/-- `alarm_issued_stopped`s guard. -/
def X_alarm_issued_stopped (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLEq.eq (GetIn e.alarm e.itm e.value condNow) (enumItem "AlarmType"
    "No_Alarm"))

/-- `alarm_cleared_stopped`s guard. -/
def X_alarm_cleared_stopped (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.alarm e.itm e.value condNow) (enumItem "AlarmType" "No_Alarm")

/-- `warning_issued_stopped`s guard. -/
def X_warning_issued_stopped (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLEq.eq (GetIn e.warning e.itm e.value condNow) (enumItem
    "WarningType" "No_Warning"))

/-- `warning_cleared_stopped`s guard. -/
def X_warning_cleared_stopped (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.warning e.itm e.value condNow) (enumItem "WarningType" "No_Warning")

/-- `third`s guard. -/
def X_third (e : Env) : Condition := fun condNow =>
    Assert.DSLLe.le (seconds condNow - realOf (Get e.Alert_Sequence_Watcher e.one_before condNow))
    (600.0 : ℝ)

/-- `fewer`s guard. -/
def X_fewer (e : Env) : Condition := fun condNow =>
    Assert.DSLLt.lt (600.0 : ℝ) (seconds condNow - realOf (Get e.Alert_Sequence_Watcher e.one_before
    condNow))

/-- `third_alerted`s guard. -/
def X_third_alerted (e : Env) : Condition := fun condNow =>
    Assert.DSLLe.le (seconds condNow - realOf (Get e.Alert_Sequence_Watcher e.one_before condNow))
    (600.0 : ℝ)

/-- `fewer_alerted`s guard. -/
def X_fewer_alerted (e : Env) : Condition := fun condNow =>
    Assert.DSLLt.lt (600.0 : ℝ) (seconds condNow - realOf (Get e.Alert_Sequence_Watcher e.one_before
    condNow))

/-- `hear_alarm`'s condition (its source's occurrence `o`). -/
def X_hear_alarm (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alarm) condNow) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.alarm e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.alarm) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.alarm
    e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.warning)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.warning e.incomingBuffer e.elements u)))))

/-- `hear_warning`'s condition (its source's occurrence `o`). -/
def X_hear_warning (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.warning) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.warning e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.alarm) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.alarm
    e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.warning)
    u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.warning e.incomingBuffer e.elements u)))))

/-- `stop`'s condition (its source's occurrence `o`). -/
def X_stop (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.stop_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.stop_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.stop_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.stop_button_pressed e.incomingBuffer e.elements u))))

/-- `hear_alarm_stopped`'s condition (its source's occurrence `o`). -/
def X_hear_alarm_stopped (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alarm) condNow) (∃ (v
    : Item), Assert.DSLMem.mem v (GetIn e.alarm e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.alarm) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.alarm
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.warning) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.warning
    e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.start_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed
    e.incomingBuffer e.elements u))))))

/-- `hear_warning_stopped`'s condition (its source's occurrence `o`). -/
def X_hear_warning_stopped (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.warning) condNow) (∃
    (v : Item), Assert.DSLMem.mem v (GetIn e.warning e.incomingBuffer e.elements condNow))) (∀ u ∈
    Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.alarm) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.alarm
    e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.warning) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.warning
    e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.start_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed
    e.incomingBuffer e.elements u))))))

/-- `start_`'s condition (its source's occurrence `o`). -/
def X_start_ (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.alarm) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.alarm e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.warning) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.warning e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.start_button_pressed e.incomingBuffer e.elements u))))))

/-- `start_alerted`'s condition (its source's occurrence `o`). -/
def X_start_alerted (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.start_button_pressed)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.start_button_pressed e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.start_button_pressed) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.start_button_pressed e.incomingBuffer e.elements u))))

/-- `heard_alarm/serban`:  << (not (I[[alarm::itm::value,now]] = AlarmType::No_Alarm)) or (I[[alarm::itm::value,now]] = AlarmType::No_Alarm) >> -/
def «heard_alarm/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLNot.neg (Assert.DSLEq.eq (GetIn e.alarm e.itm e.value condNow)
    (enumItem "AlarmType" "No_Alarm"))) (Assert.DSLEq.eq (GetIn e.alarm e.itm e.value condNow)
    (enumItem "AlarmType" "No_Alarm"))

/-- `heard_warning/serban`:  << (not (I[[warning::itm::value,now]] = WarningType::No_Warning)) or (I[[warning::itm::value,now]] = WarningType::No_Warning) >> -/
def «heard_warning/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLNot.neg (Assert.DSLEq.eq (GetIn e.warning e.itm e.value condNow)
    (enumItem "WarningType" "No_Warning"))) (Assert.DSLEq.eq (GetIn e.warning e.itm e.value condNow)
    (enumItem "WarningType" "No_Warning"))

/-- `ended/serban`:  << (seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0) or (seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) > 600.0) >> -/
def «ended/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLLe.le (seconds condNow - realOf (Get e.Alert_Sequence_Watcher
    e.one_before condNow)) (600.0 : ℝ)) (Assert.DSLLt.lt (600.0 : ℝ) (seconds condNow - realOf (Get
    e.Alert_Sequence_Watcher e.one_before condNow)))

/-- `third/P`:  << seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0 >> -/
def «third/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLLe.le (seconds condNow - realOf (Get e.Alert_Sequence_Watcher e.one_before condNow))
    (600.0 : ℝ)

/-- `third.1/Q`:  << ALERT_STOP_START() >> -/
def «third.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLLe.le (seconds condNow - realOf (Get e.iPCA_Assertions e.FIRST_OF_THREE condNow))
    (realOf (Get e.iPCA_Properties e.Alert_Sequence_Period_s condNow))

/-- `third.2/Q`:  << I[[Alert_Sequence_Watcher::one_before,now]] = I[[Alert_Sequence_Watcher::latest,now]] >> -/
def «third.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alert_Sequence_Watcher e.one_before condNow) (Get
    e.Alert_Sequence_Watcher e.latest condNow)

/-- `third.2/W`:  << I[[Alert_Sequence_Watcher::latest,now]] = I[[Alert_Sequence_Watcher::latest,now]] >> -/
def «third.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.Alert_Sequence_Watcher e.latest condNow) (Get e.Alert_Sequence_Watcher
    e.latest condNow)

/-- `fewer/P`:  << seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) > 600.0 >> -/
def «fewer/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLLt.lt (600.0 : ℝ) (seconds condNow - realOf (Get e.Alert_Sequence_Watcher e.one_before
    condNow))

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `hear_alarm`:  `first start; then accept AadlEvent via alarm; then done;` does. -/
def «sem:hear_alarm» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `hear_warning`:  `first start; then accept AadlEvent via warning; then done;` does. -/
def «sem:hear_warning» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `stop`:  `first start; then accept AadlEvent via stop_button_pressed; then done;` does. -/
def «sem:stop» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `hear_alarm_stopped`:  `first start; then accept AadlEvent via alarm; then done;` does. -/
def «sem:hear_alarm_stopped» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `hear_warning_stopped`:  `first start; then accept AadlEvent via warning; then done;` does. -/
def «sem:hear_warning_stopped» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `start_`:  `first start; then accept AadlEvent via start_button_pressed; then done;` does. -/
def «sem:start_» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `third.1`:  `send new AadlEvent() via alert_stop_start` does. -/
def «sem:third.1» (e : Env) (a : Occurrence) : Prop :=
  ((«third/P» e) (birth a) → («third/P» e) (effectiveEnd a)) ∧ Occurs e.alert_stop_start (effectiveEnd a)

/-- What a performance `a` of `third.2`:  `assign one_before := latest` does. -/
def «sem:third.2» (e : Env) (a : Occurrence) : Prop :=
  ((«third.2/W» e) (birth a) → («third.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `third.3`:  `assign latest := seconds(localClock.currentTime)` does. -/
def «sem:third.3» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `third`:  `first start; then send new AadlEvent() via alert_stop_start { @Assert{k=AssertKi` does. -/
def «sem:third» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («third/P» e) a a1 ∧ Carry («third.1/Q» e) a1 a2 ∧ Carry («third.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:third.1» e a1 ∧ «sem:third.2» e a2 ∧ «sem:third.3» e a3

/-- What a performance `a` of `fewer`:  `first start; then assign one_before := latest { @Assert{k=AssertKind::post; f="<` does. -/
def «sem:fewer» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `start_alerted`:  `first start; then accept AadlEvent via start_button_pressed; then done;` does. -/
def «sem:start_alerted» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `third_alerted.1`:  `send new AadlEvent() via alert_stop_start` does. -/
def «sem:third_alerted.1» (e : Env) (a : Occurrence) : Prop :=
  ((«third/P» e) (birth a) → («third/P» e) (effectiveEnd a)) ∧ Occurs e.alert_stop_start (effectiveEnd a)

/-- What a performance `a` of `third_alerted.2`:  `assign one_before := latest` does. -/
def «sem:third_alerted.2» (e : Env) (a : Occurrence) : Prop :=
  ((«third.2/W» e) (birth a) → («third.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `third_alerted.3`:  `assign latest := seconds(localClock.currentTime)` does. -/
def «sem:third_alerted.3» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `third_alerted`:  `first start; then send new AadlEvent() via alert_stop_start { @Assert{k=AssertKi` does. -/
def «sem:third_alerted» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («third/P» e) a a1 ∧ Carry («third.1/Q» e) a1 a2 ∧ Carry («third.2/Q» e) a2 a3 ∧ CarryDone (fun _ => True) a3 a ∧
    «sem:third_alerted.1» e a1 ∧ «sem:third_alerted.2» e a2 ∧ «sem:third_alerted.3» e a3

/-- What a performance `a` of `fewer_alerted`:  `first start; then assign one_before := latest { @Assert{k=AssertKind::post; f="<` does. -/
def «sem:fewer_alerted» (e : Env) (a : Occurrence) : Prop :=
  True

open ASW_2.Alert_Sequence_Watcher.i in
section
theorem «tri:hear_alarm» (e : Env) (a : Occurrence) (h : «sem:hear_alarm» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:hear_warning» (e : Env) (a : Occurrence) (h : «sem:hear_warning» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:stop» (e : Env) (a : Occurrence) (h : «sem:stop» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:hear_alarm_stopped» (e : Env) (a : Occurrence) (h : «sem:hear_alarm_stopped» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:hear_warning_stopped» (e : Env) (a : Occurrence) (h : «sem:hear_warning_stopped» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:start_» (e : Env) (a : Occurrence) (h : «sem:start_» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:third.1» (e : Env) (a : Occurrence) (h : «sem:third.1» e a) :
    Triple («third/P» e) a («third.1/Q» e) :=
  (reduce_send_event_port (M := («third/P» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («third.1.2» _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:third.2» (e : Env) (a : Occurrence) (h : «sem:third.2» e a) :
    Triple («third.1/Q» e) a («third.2/Q» e) :=
  reduce_assignment h (fun t h => («third.2.1» _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:third.3» (e : Env) (a : Occurrence) (h : «sem:third.3» e a) :
    Triple («third.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:third» (e : Env) (a : Occurrence) (h : «sem:third» e a) :
    Triple («third/P» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:fewer» (e : Env) (a : Occurrence) (h : «sem:fewer» e a) :
    Triple («fewer/P» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:start_alerted» (e : Env) (a : Occurrence) (h : «sem:start_alerted» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:third_alerted.1» (e : Env) (a : Occurrence) (h : «sem:third_alerted.1» e a) :
    Triple («third/P» e) a («third.1/Q» e) :=
  (reduce_send_event_port (M := («third/P» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («third_alerted.1.2» _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:third_alerted.2» (e : Env) (a : Occurrence) (h : «sem:third_alerted.2» e a) :
    Triple («third.1/Q» e) a («third.2/Q» e) :=
  reduce_assignment h (fun t h => («third_alerted.2.1» _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:third_alerted.3» (e : Env) (a : Occurrence) (h : «sem:third_alerted.3» e a) :
    Triple («third.2/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:third_alerted» (e : Env) (a : Occurrence) (h : «sem:third_alerted» e a) :
    Triple («third/P» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:fewer_alerted» (e : Env) (a : Occurrence) (h : «sem:fewer_alerted» e a) :
    Triple («fewer/P» e) a (fun _ => True) :=
  fun _ => trivial

/-! ### Reaching each send:  a performance of each node above it, its P true when it starts,
sends, with the port's guaranty true when the send starts -/

theorem «out:third.1@third.1» (e : Env) (a : Occurrence) (h : «sem:third.1» e a) (hP : («third/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alert_stop_start (effectiveEnd snd) ∧ («third.1/Q» e) (birth snd) :=
  ⟨a, h.2, («third.1.1» _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:third.1@third» (e : Env) (a : Occurrence) (h : «sem:third» e a) (hP : («third/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alert_stop_start (effectiveEnd snd) ∧ («third.1/Q» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     exact «out:third.1@third.1» e a1 hs1 p1

theorem «out:third_alerted.1@third_alerted.1» (e : Env) (a : Occurrence) (h : «sem:third_alerted.1» e a) (hP : («third/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alert_stop_start (effectiveEnd snd) ∧ («third.1/Q» e) (birth snd) :=
  ⟨a, h.2, («third_alerted.1.1» _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:third_alerted.1@third_alerted» (e : Env) (a : Occurrence) (h : «sem:third_alerted» e a) (hP : («third/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.alert_stop_start (effectiveEnd snd) ∧ («third.1/Q» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst hP
     exact «out:third_alerted.1@third_alerted.1» e a1 hs1 p1

end

/-! ## Its state machine -/

inductive State | powerOn | watching | heard_alarm | alerted | heard_warning | stopped | stopped_alarm | stopped_alerted | stopped_warning | ended | ended_alerted

inductive Trans
  | begin
  | hear_alarm
  | alarm_issued
  | alarm_cleared
  | hear_warning
  | warning_issued
  | warning_cleared
  | stop
  | hear_alarm_stopped
  | alarm_issued_stopped
  | alarm_cleared_stopped
  | hear_warning_stopped
  | warning_issued_stopped
  | warning_cleared_stopped
  | start_
  | third
  | fewer
  | start_alerted
  | third_alerted
  | fewer_alerted

def assertion (e : Env) : State → Condition
  | .powerOn => (fun _ => True)
  | .watching => (fun _ => True)
  | .heard_alarm => (fun _ => True)
  | .alerted => (fun _ => True)
  | .heard_warning => (fun _ => True)
  | .stopped => (fun _ => True)
  | .stopped_alarm => (fun _ => True)
  | .stopped_alerted => (fun _ => True)
  | .stopped_warning => (fun _ => True)
  | .ended => (fun _ => True)
  | .ended_alerted => (fun _ => True)

def source : Trans → State
  | .begin => .powerOn
  | .hear_alarm => .watching
  | .alarm_issued => .heard_alarm
  | .alarm_cleared => .heard_alarm
  | .hear_warning => .watching
  | .warning_issued => .heard_warning
  | .warning_cleared => .heard_warning
  | .stop => .alerted
  | .hear_alarm_stopped => .stopped
  | .alarm_issued_stopped => .stopped_alarm
  | .alarm_cleared_stopped => .stopped_alarm
  | .hear_warning_stopped => .stopped
  | .warning_issued_stopped => .stopped_warning
  | .warning_cleared_stopped => .stopped_warning
  | .start_ => .stopped
  | .third => .ended
  | .fewer => .ended
  | .start_alerted => .stopped_alerted
  | .third_alerted => .ended_alerted
  | .fewer_alerted => .ended_alerted

def target : Trans → State
  | .begin => .watching
  | .hear_alarm => .heard_alarm
  | .alarm_issued => .alerted
  | .alarm_cleared => .watching
  | .hear_warning => .heard_warning
  | .warning_issued => .alerted
  | .warning_cleared => .watching
  | .stop => .stopped
  | .hear_alarm_stopped => .stopped_alarm
  | .alarm_issued_stopped => .stopped_alerted
  | .alarm_cleared_stopped => .stopped
  | .hear_warning_stopped => .stopped_warning
  | .warning_issued_stopped => .stopped_alerted
  | .warning_cleared_stopped => .stopped
  | .start_ => .ended
  | .third => .watching
  | .fewer => .watching
  | .start_alerted => .ended_alerted
  | .third_alerted => .alerted
  | .fewer_alerted => .alerted

def condition (e : Env) : Trans → Occurrence → Condition
  | .begin, _ => (fun _ => True)
  | .hear_alarm, o => (X_hear_alarm e o)
  | .alarm_issued, _ => (X_alarm_issued e)
  | .alarm_cleared, _ => (X_alarm_cleared e)
  | .hear_warning, o => (X_hear_warning e o)
  | .warning_issued, _ => (X_warning_issued e)
  | .warning_cleared, _ => (X_warning_cleared e)
  | .stop, o => (X_stop e o)
  | .hear_alarm_stopped, o => (X_hear_alarm_stopped e o)
  | .alarm_issued_stopped, _ => (X_alarm_issued_stopped e)
  | .alarm_cleared_stopped, _ => (X_alarm_cleared_stopped e)
  | .hear_warning_stopped, o => (X_hear_warning_stopped e o)
  | .warning_issued_stopped, _ => (X_warning_issued_stopped e)
  | .warning_cleared_stopped, _ => (X_warning_cleared_stopped e)
  | .start_, o => (X_start_ e o)
  | .third, _ => (X_third e)
  | .fewer, _ => (X_fewer e)
  | .start_alerted, o => (X_start_alerted e o)
  | .third_alerted, _ => (X_third_alerted e)
  | .fewer_alerted, _ => (X_fewer_alerted e)

def complete : State → Prop
  | .powerOn => False
  | .watching => True
  | .heard_alarm => False
  | .alerted => True
  | .heard_warning => False
  | .stopped => True
  | .stopped_alarm => False
  | .stopped_alerted => True
  | .stopped_warning => False
  | .ended => False
  | .ended_alerted => False

def execution : State → Prop
  | .powerOn => True
  | .watching => False
  | .heard_alarm => True
  | .alerted => False
  | .heard_warning => True
  | .stopped => False
  | .stopped_alarm => True
  | .stopped_alerted => False
  | .stopped_warning => True
  | .ended => True
  | .ended_alerted => True

/-- What a performance `a` of each transition does:  its effect `eff`, what its precondition
gives at the dispatch carried to `eff`'s start, and what each of `eff`'s actions does. -/
def performs (e : Env) : Trans → Occurrence → Occurrence → Prop
  | .begin, _, _ => True
  | .hear_alarm, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:hear_alarm» e eff
  | .alarm_issued, _, _ => True
  | .alarm_cleared, _, _ => True
  | .hear_warning, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:hear_warning» e eff
  | .warning_issued, _, _ => True
  | .warning_cleared, _, _ => True
  | .stop, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:stop» e eff
  | .hear_alarm_stopped, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:hear_alarm_stopped» e eff
  | .alarm_issued_stopped, _, _ => True
  | .alarm_cleared_stopped, _, _ => True
  | .hear_warning_stopped, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:hear_warning_stopped» e eff
  | .warning_issued_stopped, _, _ => True
  | .warning_cleared_stopped, _, _ => True
  | .start_, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:start_» e eff
  | .third, _, a => ∃ eff : Occurrence, CarryTest («third/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:third» e eff
  | .fewer, _, a => ∃ eff : Occurrence, CarryTest («fewer/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:fewer» e eff
  | .start_alerted, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:start_alerted» e eff
  | .third_alerted, _, a => ∃ eff : Occurrence, CarryTest («third/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:third_alerted» e eff
  | .fewer_alerted, _, a => ∃ eff : Occurrence, CarryTest («fewer/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:fewer_alerted» e eff

/-- Alert_Sequence_Watcher.i's state machine as `PO.Machine` sees it. -/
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

open ASW_2.Alert_Sequence_Watcher.i in
theorem vc_transition (e : Env) (τ : Trans) (o a : Occurrence) (hp : performs e τ o a) :
    Triple ((machine e).pre τ o) a (assertion e (target τ)) := by
  cases τ
  · -- begin:  powerOn -> watching
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- hear_alarm:  watching -> heard_alarm
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.hear_alarm o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:hear_alarm» e eff hs (hc (hpre _ hP))
  · -- alarm_issued:  heard_alarm -> alerted
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- alarm_cleared:  heard_alarm -> watching
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- hear_warning:  watching -> heard_warning
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.hear_warning o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:hear_warning» e eff hs (hc (hpre _ hP))
  · -- warning_issued:  heard_warning -> alerted
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- warning_cleared:  heard_warning -> watching
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- stop:  alerted -> stopped
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.stop o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:stop» e eff hs (hc (hpre _ hP))
  · -- hear_alarm_stopped:  stopped -> stopped_alarm
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.hear_alarm_stopped o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:hear_alarm_stopped» e eff hs (hc (hpre _ hP))
  · -- alarm_issued_stopped:  stopped_alarm -> stopped_alerted
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- alarm_cleared_stopped:  stopped_alarm -> stopped
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- hear_warning_stopped:  stopped -> stopped_warning
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.hear_warning_stopped o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:hear_warning_stopped» e eff hs (hc (hpre _ hP))
  · -- warning_issued_stopped:  stopped_warning -> stopped_alerted
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- warning_cleared_stopped:  stopped_warning -> stopped
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- start_:  stopped -> ended
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.start_ o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:start_» e eff hs (hc (hpre _ hP))
  · -- third:  ended -> watching
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.third o t → («third/P» e) t := fun t h => h.2
    exact fun hP => he ▸ «tri:third» e eff hs (hc (hpre _ hP))
  · -- fewer:  ended -> watching
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.fewer o t → («fewer/P» e) t := fun t h => h.2
    exact fun hP => he ▸ «tri:fewer» e eff hs (hc (hpre _ hP))
  · -- start_alerted:  stopped_alerted -> ended_alerted
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.start_alerted o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:start_alerted» e eff hs (hc (hpre _ hP))
  · -- third_alerted:  ended_alerted -> alerted
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.third_alerted o t → («third/P» e) t := fun t h => h.2
    exact fun hP => he ▸ «tri:third_alerted» e eff hs (hc (hpre _ hP))
  · -- fewer_alerted:  ended_alerted -> alerted
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.fewer_alerted o t → («fewer/P» e) t := fun t h => h.2
    exact fun hP => he ▸ «tri:fewer_alerted» e eff hs (hc (hpre _ hP))

open ASW_2.Alert_Sequence_Watcher.i in
/-- Alert_Sequence_Watcher.i's verification conditions hold. -/
theorem vcs (e : Env) : VCs (machine e) where
  transition τ o a hp := vc_transition e τ o a hp
  invariant s hs t hM := by
    cases s
    · exact hs.elim
    · trivial
    · exact hs.elim
    · trivial
    · exact hs.elim
    · trivial
    · exact hs.elim
    · trivial
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim
  serban s hs t hM := by
    cases s
    · exact ⟨.begin, rfl, fun _ => trivial⟩
    · exact hs.elim
    · have h : («heard_alarm/serban» e) t := (heard_alarm_serban _ _ _ _ _ _ _ _ _ _ (e.assume t))
      rcases h with h | h
      · exact ⟨.alarm_issued, rfl, fun _ => h⟩
      · exact ⟨.alarm_cleared, rfl, fun _ => h⟩
    · exact hs.elim
    · have h : («heard_warning/serban» e) t := (heard_warning_serban _ _ _ _ _ _ _ _ _ _ (e.assume t))
      rcases h with h | h
      · exact ⟨.warning_issued, rfl, fun _ => h⟩
      · exact ⟨.warning_cleared, rfl, fun _ => h⟩
    · exact hs.elim
    · have h : («heard_alarm/serban» e) t := (stopped_alarm_serban _ _ _ _ _ _ _ _ _ _ (e.assume t))
      rcases h with h | h
      · exact ⟨.alarm_issued_stopped, rfl, fun _ => h⟩
      · exact ⟨.alarm_cleared_stopped, rfl, fun _ => h⟩
    · exact hs.elim
    · have h : («heard_warning/serban» e) t := (stopped_warning_serban _ _ _ _ _ _ _ _ _ _ (e.assume t))
      rcases h with h | h
      · exact ⟨.warning_issued_stopped, rfl, fun _ => h⟩
      · exact ⟨.warning_cleared_stopped, rfl, fun _ => h⟩
    · have h : («ended/serban» e) t := (ended_serban _ _ _ _ _ _ _ (e.assume t))
      rcases h with h | h
      · exact ⟨.third, rfl, fun _ => h⟩
      · exact ⟨.fewer, rfl, fun _ => h⟩
    · have h : («ended/serban» e) t := (ended_alerted_serban _ _ _ _ _ _ _ (e.assume t))
      rcases h with h | h
      · exact ⟨.third_alerted, rfl, fun _ => h⟩
      · exact ⟨.fewer_alerted, rfl, fun _ => h⟩

/-- **Alert_Sequence_Watcher.i is correct.**  Every run of its state machine (`PO.Run`) that starts in `powerOn`
with its assertion true is correct (`PO.Correct`). -/
theorem ASW_correct (e : Env) {n : ℕ} (r : Run (machine e) n)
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

open ASW_2.Alert_Sequence_Watcher.i in
/-- Whenever `third` is taken, its send `third.1` via `alert_stop_start` is performed, with `alert_stop_start`'s guaranty true when it starts. -/
theorem «sends:third.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.third) :
    ∃ snd : Occurrence, Occurs e.alert_stop_start (effectiveEnd snd) ∧ («third.1/Q» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (ASW_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.third (r.stateOcc i) t → («third/P» e) t := fun t h => h.2
  exact «out:third.1@third» e eff hs (hc (hpre _ hP))

open ASW_2.Alert_Sequence_Watcher.i in
/-- Whenever `third_alerted` is taken, its send `third_alerted.1` via `alert_stop_start` is performed, with `alert_stop_start`'s guaranty true when it starts. -/
theorem «sends:third_alerted.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.third_alerted) :
    ∃ snd : Occurrence, Occurs e.alert_stop_start (effectiveEnd snd) ∧ («third.1/Q» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (ASW_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.third_alerted (r.stateOcc i) t → («third/P» e) t := fun t h => h.2
  exact «out:third_alerted.1@third_alerted» e eff hs (hc (hpre _ hP))

end ASW
