import PO
import PBC_2
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-!
# PBC:  Patient_Bolus_Checker.i is correct

Written by the SFS Proof Assistant's `Correct.py` from `PBC_0.po` .. `PBC_2.po`, its obligations
proved in `PBC_2.lean`:  regenerate it, rather than edit it, when they change.

- `machine`:  Patient_Bolus_Checker.i's state machine as `PO.Machine` sees it:  4 states, 1 of them complete,
  and 6 transitions;
- `vc_transition`:  each transition's VC from its obligations, each rule of its reduction one of
  `PO`'s or `SFS`'s soundness lemmas, the semantics of each action of its effect what the
  transition's performance does (`performs`);  what its precondition gives is taken at the
  dispatch, where its `NoneSince` holds, and only that is carried into the effect;
- `vcs`:  with each complete state's invariant VC and each Serban's theorem;
- `PBC_correct`:  every run of it that starts in `powerOn` is correct (`PO.machine_correct`).

Each condition is the term `cond%` elaborates its formula to, read back from Lean, so that
`po_apply` unifies it with the obligations' theorems.
-/

namespace PBC

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Patient_Bolus_Checker.i's features, as its obligations bind them, and its assumptions (VCgen's, every
obligation's `A`), which hold at every instant. -/
structure Env where
  PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop
  patient_button_request : Occurrence
  MINIMUM_TIME_BETWEEN_BOLUS : KerML.Root.Element
  Patient_Bolus_Checker : Occurrence
  last_patient_bolus : KerML.Root.Element
  LAST_PATIENT_BOLUS : KerML.Root.Element
  iPCA_Assertions : Occurrence
  PATIENT_BUTTON_REQUEST : KerML.Root.Element
  itm : KerML.Root.Element
  value : KerML.Root.Element
  minimum_time_between_bolus : Occurrence
  bolus_allowed : KerML.Root.Element
  vtbi : Occurrence
  PRESCRIBED_VTBI : KerML.Root.Element
  max_drug_per_hour : Occurrence
  MAX_DRUG_PER_HOUR : KerML.Root.Element
  drug_in_last_hour : Occurrence
  DRUG_IN_LAST_HOUR : KerML.Root.Element
  quit : Occurrence
  incomingBuffer : KerML.Root.Element
  elements : KerML.Root.Element
  patient_request_not_too_soon : Occurrence
  bolus_withheld : Occurrence
  patient_request_too_soon : Occurrence
  assume : ∀ condNow : Time,
    Assert.DSLAnd.conj (∀ (x : Time), Assert.DSLAnd.conj (PATIENT_REQUEST_NOT_TOO_SOON x →
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond patient_button_request) x)
    (Assert.DSLNot.neg (∃ (t : Time), Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds x - realOf (Get
    Patient_Bolus_Checker MINIMUM_TIME_BETWEEN_BOLUS x)) (seconds t)) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (seconds t) (seconds x)) (PATIENT_REQUEST_NOT_TOO_SOON t)))))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond patient_button_request) x)
    (Assert.DSLNot.neg (∃ (t : Time), Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds x - realOf (Get
    Patient_Bolus_Checker MINIMUM_TIME_BETWEEN_BOLUS x)) (seconds t)) (Assert.DSLAnd.conj
    (Assert.DSLLt.lt (seconds t) (seconds x)) (PATIENT_REQUEST_NOT_TOO_SOON t)))) →
    PATIENT_REQUEST_NOT_TOO_SOON x)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get Patient_Bolus_Checker
    last_patient_bolus condNow) (Get iPCA_Assertions LAST_PATIENT_BOLUS condNow))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond patient_button_request) condNow →
    Assert.DSLEq.eq (Get Patient_Bolus_Checker MINIMUM_TIME_BETWEEN_BOLUS condNow) (Get
    Patient_Bolus_Checker MINIMUM_TIME_BETWEEN_BOLUS (instant (seconds condNow))))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond patient_button_request) condNow →
    Assert.DSLEq.eq (Get iPCA_Assertions PATIENT_BUTTON_REQUEST condNow) trueItem)
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get Patient_Bolus_Checker MINIMUM_TIME_BETWEEN_BOLUS
    condNow) (GetIn minimum_time_between_bolus itm value condNow)) (Assert.DSLAnd.conj
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get Patient_Bolus_Checker bolus_allowed condNow) trueItem)
    (Assert.DSLEq.eq (Get Patient_Bolus_Checker bolus_allowed condNow) falseItem))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn minimum_time_between_bolus itm value
    condNow)) (realOf (Get iPCA_Assertions MINIMUM_TIME_BETWEEN_BOLUS condNow))) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (realOf (GetIn vtbi itm value condNow)) (realOf (Get iPCA_Assertions
    PRESCRIBED_VTBI condNow))) (Assert.DSLAnd.conj (Assert.DSLEq.eq (realOf (GetIn max_drug_per_hour
    itm value condNow)) (realOf (Get iPCA_Assertions MAX_DRUG_PER_HOUR condNow))) (Assert.DSLEq.eq
    (realOf (GetIn drug_in_last_hour itm value condNow)) (realOf (Get iPCA_Assertions
    DRUG_IN_LAST_HOUR condNow)))))))))))

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `M_powerOn`:  << seconds(now) = 0 >> -/
def M_powerOn (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (seconds condNow) (0 : ℝ)

/-- `M_run`:  << LPB() >> -/
def M_run (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Patient_Bolus_Checker e.bolus_allowed condNow)
    trueItem → Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON (instantOf (Get
    e.Patient_Bolus_Checker e.last_patient_bolus condNow))) (Assert.DSLNot.neg (∃ (t : Time),
    Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds (instantOf (Get e.Patient_Bolus_Checker
    e.last_patient_bolus condNow))) (seconds t)) (Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t)
    (seconds condNow)) (e.PATIENT_REQUEST_NOT_TOO_SOON t))))) (Assert.DSLEq.eq (Get
    e.Patient_Bolus_Checker e.bolus_allowed condNow) falseItem → Assert.DSLNot.neg (∃ (t : Time),
    Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t) (seconds condNow))
    (e.PATIENT_REQUEST_NOT_TOO_SOON t)))

/-- `M_check_last_bolus_time`:  << LPB() and patient_button_request@now >> -/
def M_check_last_bolus_time (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Patient_Bolus_Checker
    e.bolus_allowed condNow) trueItem → Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON
    (instantOf (Get e.Patient_Bolus_Checker e.last_patient_bolus condNow))) (Assert.DSLNot.neg (∃ (t
    : Time), Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds (instantOf (Get e.Patient_Bolus_Checker
    e.last_patient_bolus condNow))) (seconds t)) (Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t)
    (seconds condNow)) (e.PATIENT_REQUEST_NOT_TOO_SOON t))))) (Assert.DSLEq.eq (Get
    e.Patient_Bolus_Checker e.bolus_allowed condNow) falseItem → Assert.DSLNot.neg (∃ (t : Time),
    Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t) (seconds condNow))
    (e.PATIENT_REQUEST_NOT_TOO_SOON t)))) (interpAt (Assert.DSLCond.toCond e.patient_button_request)
    condNow)

/-- `Inv`:  << (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t) and seconds(t) < seconds(now) and PATIENT_REQUEST_NO ... >> -/
def Inv (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Patient_Bolus_Checker e.bolus_allowed condNow)
    trueItem → Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON (instantOf (Get
    e.Patient_Bolus_Checker e.last_patient_bolus condNow))) (Assert.DSLNot.neg (∃ (t : Time),
    Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds (instantOf (Get e.Patient_Bolus_Checker
    e.last_patient_bolus condNow))) (seconds t)) (Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t)
    (seconds condNow)) (e.PATIENT_REQUEST_NOT_TOO_SOON t))))) (Assert.DSLEq.eq (Get
    e.Patient_Bolus_Checker e.bolus_allowed condNow) falseItem → Assert.DSLNot.neg (∃ (t : Time),
    Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t) (seconds condNow))
    (e.PATIENT_REQUEST_NOT_TOO_SOON t)))

/-- `nottoosoon`s guard. -/
def X_nottoosoon (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLNot.neg (Assert.DSLEq.eq (Get
    e.Patient_Bolus_Checker e.bolus_allowed condNow) trueItem)) (Assert.DSLLt.lt (seconds (instantOf
    (Get e.Patient_Bolus_Checker e.last_patient_bolus condNow))) (seconds condNow - realOf (GetIn
    e.minimum_time_between_bolus e.itm e.value condNow)))) (Assert.DSLLe.le (realOf (GetIn
    e.drug_in_last_hour e.itm e.value condNow) + realOf (GetIn e.vtbi e.itm e.value condNow))
    (realOf (GetIn e.max_drug_per_hour e.itm e.value condNow)))

/-- `overlimit`s guard. -/
def X_overlimit (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLNot.neg (Assert.DSLEq.eq (Get
    e.Patient_Bolus_Checker e.bolus_allowed condNow) trueItem)) (Assert.DSLLt.lt (seconds (instantOf
    (Get e.Patient_Bolus_Checker e.last_patient_bolus condNow))) (seconds condNow - realOf (GetIn
    e.minimum_time_between_bolus e.itm e.value condNow)))) (Assert.DSLLt.lt (realOf (GetIn
    e.max_drug_per_hour e.itm e.value condNow)) (realOf (GetIn e.drug_in_last_hour e.itm e.value
    condNow) + realOf (GetIn e.vtbi e.itm e.value condNow)))

/-- `toosoon`s guard. -/
def X_toosoon (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Patient_Bolus_Checker e.bolus_allowed condNow)
    trueItem) (Assert.DSLLe.le (seconds condNow - realOf (GetIn e.minimum_time_between_bolus e.itm
    e.value condNow)) (seconds (instantOf (Get e.Patient_Bolus_Checker e.last_patient_bolus
    condNow))))

/-- `button`'s condition (its source's occurrence `o`). -/
def X_button (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.patient_button_request) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.patient_button_request e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_button_request) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.patient_button_request e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.quit
    e.incomingBuffer e.elements u)))))

/-- `quit_run`'s condition (its source's occurrence `o`). -/
def X_quit_run (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) condNow) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.quit e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico
    (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.patient_button_request) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.patient_button_request e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.quit
    e.incomingBuffer e.elements u)))))

/-- `check_last_bolus_time/serban`:  << (((not (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true)) or (seconds(now) - realOf(I[[minimum_time_between_bolus::itm::value,now]]) > seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]))) and (realOf(I[[drug_in_last_hour::itm::value,now]]) + realOf(I[[vtbi::itm::value,now]]) <= realOf( ... >> -/
def «check_last_bolus_time/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLNot.neg (Assert.DSLEq.eq
    (Get e.Patient_Bolus_Checker e.bolus_allowed condNow) trueItem)) (Assert.DSLLt.lt (seconds
    (instantOf (Get e.Patient_Bolus_Checker e.last_patient_bolus condNow))) (seconds condNow -
    realOf (GetIn e.minimum_time_between_bolus e.itm e.value condNow)))) (Assert.DSLLe.le (realOf
    (GetIn e.drug_in_last_hour e.itm e.value condNow) + realOf (GetIn e.vtbi e.itm e.value condNow))
    (realOf (GetIn e.max_drug_per_hour e.itm e.value condNow)))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLNot.neg (Assert.DSLEq.eq (Get
    e.Patient_Bolus_Checker e.bolus_allowed condNow) trueItem)) (Assert.DSLLt.lt (seconds (instantOf
    (Get e.Patient_Bolus_Checker e.last_patient_bolus condNow))) (seconds condNow - realOf (GetIn
    e.minimum_time_between_bolus e.itm e.value condNow)))) (Assert.DSLLt.lt (realOf (GetIn
    e.max_drug_per_hour e.itm e.value condNow)) (realOf (GetIn e.drug_in_last_hour e.itm e.value
    condNow) + realOf (GetIn e.vtbi e.itm e.value condNow)))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.Patient_Bolus_Checker e.bolus_allowed condNow) trueItem) (Assert.DSLLe.le (seconds
    condNow - realOf (GetIn e.minimum_time_between_bolus e.itm e.value condNow)) (seconds (instantOf
    (Get e.Patient_Bolus_Checker e.last_patient_bolus condNow))))))

/-- `go.1/W`:  << ((false = true implies (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t) and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and (false = false imp ... >> -/
def «go.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq falseItem trueItem → Assert.DSLAnd.conj
    (e.PATIENT_REQUEST_NOT_TOO_SOON (instantOf (Get e.Patient_Bolus_Checker e.last_patient_bolus
    condNow))) (Assert.DSLNot.neg (∃ (t : Time), Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds
    (instantOf (Get e.Patient_Bolus_Checker e.last_patient_bolus condNow))) (seconds t))
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t) (seconds condNow))
    (e.PATIENT_REQUEST_NOT_TOO_SOON t))))) (Assert.DSLEq.eq falseItem falseItem → Assert.DSLNot.neg
    (∃ (t : Time), Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t) (seconds condNow))
    (e.PATIENT_REQUEST_NOT_TOO_SOON t)))

/-- `nottoosoon/P`:  << (LPB() and patient_button_request@now) and (((not (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true)) or (seconds(now) - realOf(I[[minimum_time_between_bolus::itm::value,now]]) > seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]))) and (realOf(I[[drug_in_last_hour::itm::value,now]]) + r ... >> -/
def «nottoosoon/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Patient_Bolus_Checker e.bolus_allowed condNow) trueItem → Assert.DSLAnd.conj
    (e.PATIENT_REQUEST_NOT_TOO_SOON (instantOf (Get e.Patient_Bolus_Checker e.last_patient_bolus
    condNow))) (Assert.DSLNot.neg (∃ (t : Time), Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds
    (instantOf (Get e.Patient_Bolus_Checker e.last_patient_bolus condNow))) (seconds t))
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t) (seconds condNow))
    (e.PATIENT_REQUEST_NOT_TOO_SOON t))))) (Assert.DSLEq.eq (Get e.Patient_Bolus_Checker
    e.bolus_allowed condNow) falseItem → Assert.DSLNot.neg (∃ (t : Time), Assert.DSLAnd.conj
    (Assert.DSLLt.lt (seconds t) (seconds condNow)) (e.PATIENT_REQUEST_NOT_TOO_SOON t)))) (interpAt
    (Assert.DSLCond.toCond e.patient_button_request) condNow)) (Assert.DSLAnd.conj
    (Assert.DSLOr.disj (Assert.DSLNot.neg (Assert.DSLEq.eq (Get e.Patient_Bolus_Checker
    e.bolus_allowed condNow) trueItem)) (Assert.DSLLt.lt (seconds (instantOf (Get
    e.Patient_Bolus_Checker e.last_patient_bolus condNow))) (seconds condNow - realOf (GetIn
    e.minimum_time_between_bolus e.itm e.value condNow)))) (Assert.DSLLe.le (realOf (GetIn
    e.drug_in_last_hour e.itm e.value condNow) + realOf (GetIn e.vtbi e.itm e.value condNow))
    (realOf (GetIn e.max_drug_per_hour e.itm e.value condNow))))

/-- `nottoosoon.1/Q`:  << LPB() and patient_button_request@now and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false or seconds(now) - realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]]) > seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])) and not BOLUS_PASSES_MAX_DRUG_PER_HOUR() >> -/
def «nottoosoon.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Patient_Bolus_Checker
    e.bolus_allowed condNow) trueItem → Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON
    (instantOf (Get e.Patient_Bolus_Checker e.last_patient_bolus condNow))) (Assert.DSLNot.neg (∃ (t
    : Time), Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds (instantOf (Get e.Patient_Bolus_Checker
    e.last_patient_bolus condNow))) (seconds t)) (Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t)
    (seconds condNow)) (e.PATIENT_REQUEST_NOT_TOO_SOON t))))) (Assert.DSLEq.eq (Get
    e.Patient_Bolus_Checker e.bolus_allowed condNow) falseItem → Assert.DSLNot.neg (∃ (t : Time),
    Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t) (seconds condNow))
    (e.PATIENT_REQUEST_NOT_TOO_SOON t)))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.patient_button_request) condNow) (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Patient_Bolus_Checker e.bolus_allowed condNow) falseItem) (Assert.DSLLt.lt (seconds (instantOf
    (Get e.Patient_Bolus_Checker e.last_patient_bolus condNow))) (seconds condNow - realOf (Get
    e.Patient_Bolus_Checker e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))) (Assert.DSLNot.neg
    (Assert.DSLLt.lt (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (realOf (Get
    e.iPCA_Assertions e.DRUG_IN_LAST_HOUR condNow) + realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow))))))

/-- `nottoosoon.2/Q`:  << PATIENT_REQUEST_NOT_TOO_SOON(now) >> -/
def «nottoosoon.2/Q» (e : Env) : Condition := fun condNow =>
    e.PATIENT_REQUEST_NOT_TOO_SOON condNow

/-- `nottoosoon.3/Q`:  << PATIENT_REQUEST_NOT_TOO_SOON(now) and I[[Patient_Bolus_Checker::last_patient_bolus,now]] = now >> -/
def «nottoosoon.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON condNow) (Assert.DSLEq.eq (Get
    e.Patient_Bolus_Checker e.last_patient_bolus condNow) condNow)

/-- `nottoosoon.3/W`:  << PATIENT_REQUEST_NOT_TOO_SOON(now) and now = now >> -/
def «nottoosoon.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON condNow) (Assert.DSLEq.eq condNow condNow)

/-- `nottoosoon.4/Q`:  << PATIENT_REQUEST_NOT_TOO_SOON(now) and I[[Patient_Bolus_Checker::last_patient_bolus,now]] = now and I[[Patient_Bolus_Checker::bolus_allowed,now]] = true >> -/
def «nottoosoon.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON condNow) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.Patient_Bolus_Checker e.last_patient_bolus condNow) condNow) (Assert.DSLEq.eq (Get
    e.Patient_Bolus_Checker e.bolus_allowed condNow) trueItem))

/-- `nottoosoon.4/W`:  << PATIENT_REQUEST_NOT_TOO_SOON(now) and I[[Patient_Bolus_Checker::last_patient_bolus,now]] = now and true = true >> -/
def «nottoosoon.4/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON condNow) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.Patient_Bolus_Checker e.last_patient_bolus condNow) condNow) (Assert.DSLEq.eq trueItem
    trueItem))

/-- `patient_request_not_too_soon/M`:  << PATIENT_REQUEST_NOT_TOO_SOON(now) and not BOLUS_PASSES_MAX_DRUG_PER_HOUR() >> -/
def «patient_request_not_too_soon/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON condNow) (Assert.DSLNot.neg (Assert.DSLLt.lt
    (realOf (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (realOf (Get e.iPCA_Assertions
    e.DRUG_IN_LAST_HOUR condNow) + realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow))))

/-- `overlimit/P`:  << (LPB() and patient_button_request@now) and (((not (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true)) or (seconds(now) - realOf(I[[minimum_time_between_bolus::itm::value,now]]) > seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]))) and (realOf(I[[drug_in_last_hour::itm::value,now]]) + r ... >> -/
def «overlimit/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Patient_Bolus_Checker e.bolus_allowed condNow) trueItem → Assert.DSLAnd.conj
    (e.PATIENT_REQUEST_NOT_TOO_SOON (instantOf (Get e.Patient_Bolus_Checker e.last_patient_bolus
    condNow))) (Assert.DSLNot.neg (∃ (t : Time), Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds
    (instantOf (Get e.Patient_Bolus_Checker e.last_patient_bolus condNow))) (seconds t))
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t) (seconds condNow))
    (e.PATIENT_REQUEST_NOT_TOO_SOON t))))) (Assert.DSLEq.eq (Get e.Patient_Bolus_Checker
    e.bolus_allowed condNow) falseItem → Assert.DSLNot.neg (∃ (t : Time), Assert.DSLAnd.conj
    (Assert.DSLLt.lt (seconds t) (seconds condNow)) (e.PATIENT_REQUEST_NOT_TOO_SOON t)))) (interpAt
    (Assert.DSLCond.toCond e.patient_button_request) condNow)) (Assert.DSLAnd.conj
    (Assert.DSLOr.disj (Assert.DSLNot.neg (Assert.DSLEq.eq (Get e.Patient_Bolus_Checker
    e.bolus_allowed condNow) trueItem)) (Assert.DSLLt.lt (seconds (instantOf (Get
    e.Patient_Bolus_Checker e.last_patient_bolus condNow))) (seconds condNow - realOf (GetIn
    e.minimum_time_between_bolus e.itm e.value condNow)))) (Assert.DSLLt.lt (realOf (GetIn
    e.max_drug_per_hour e.itm e.value condNow)) (realOf (GetIn e.drug_in_last_hour e.itm e.value
    condNow) + realOf (GetIn e.vtbi e.itm e.value condNow))))

/-- `overlimit.1/Q`:  << LPB() and patient_button_request@now and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false or seconds(now) - realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]]) > seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])) and BOLUS_PASSES_MAX_DRUG_PER_HOUR() >> -/
def «overlimit.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.Patient_Bolus_Checker
    e.bolus_allowed condNow) trueItem → Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON
    (instantOf (Get e.Patient_Bolus_Checker e.last_patient_bolus condNow))) (Assert.DSLNot.neg (∃ (t
    : Time), Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds (instantOf (Get e.Patient_Bolus_Checker
    e.last_patient_bolus condNow))) (seconds t)) (Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t)
    (seconds condNow)) (e.PATIENT_REQUEST_NOT_TOO_SOON t))))) (Assert.DSLEq.eq (Get
    e.Patient_Bolus_Checker e.bolus_allowed condNow) falseItem → Assert.DSLNot.neg (∃ (t : Time),
    Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t) (seconds condNow))
    (e.PATIENT_REQUEST_NOT_TOO_SOON t)))) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.patient_button_request) condNow) (Assert.DSLAnd.conj (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.Patient_Bolus_Checker e.bolus_allowed condNow) falseItem) (Assert.DSLLt.lt (seconds (instantOf
    (Get e.Patient_Bolus_Checker e.last_patient_bolus condNow))) (seconds condNow - realOf (Get
    e.Patient_Bolus_Checker e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (realOf (Get e.iPCA_Assertions
    e.DRUG_IN_LAST_HOUR condNow) + realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)))))

/-- `bolus_withheld/M`:  << PATIENT_REQUEST_NOT_TOO_SOON(now) and BOLUS_PASSES_MAX_DRUG_PER_HOUR() >> -/
def «bolus_withheld/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON condNow) (Assert.DSLLt.lt (realOf (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)) (realOf (Get e.iPCA_Assertions
    e.DRUG_IN_LAST_HOUR condNow) + realOf (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)))

/-- `toosoon/P`:  << (LPB() and patient_button_request@now) and ((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true) and (seconds(now) - realOf(I[[minimum_time_between_bolus::itm::value,now]]) <= seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]))) >> -/
def «toosoon/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.Patient_Bolus_Checker e.bolus_allowed condNow) trueItem → Assert.DSLAnd.conj
    (e.PATIENT_REQUEST_NOT_TOO_SOON (instantOf (Get e.Patient_Bolus_Checker e.last_patient_bolus
    condNow))) (Assert.DSLNot.neg (∃ (t : Time), Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds
    (instantOf (Get e.Patient_Bolus_Checker e.last_patient_bolus condNow))) (seconds t))
    (Assert.DSLAnd.conj (Assert.DSLLt.lt (seconds t) (seconds condNow))
    (e.PATIENT_REQUEST_NOT_TOO_SOON t))))) (Assert.DSLEq.eq (Get e.Patient_Bolus_Checker
    e.bolus_allowed condNow) falseItem → Assert.DSLNot.neg (∃ (t : Time), Assert.DSLAnd.conj
    (Assert.DSLLt.lt (seconds t) (seconds condNow)) (e.PATIENT_REQUEST_NOT_TOO_SOON t)))) (interpAt
    (Assert.DSLCond.toCond e.patient_button_request) condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (Get e.Patient_Bolus_Checker e.bolus_allowed condNow) trueItem) (Assert.DSLLe.le (seconds
    condNow - realOf (GetIn e.minimum_time_between_bolus e.itm e.value condNow)) (seconds (instantOf
    (Get e.Patient_Bolus_Checker e.last_patient_bolus condNow)))))

/-- `patient_request_too_soon/M`:  << PATIENT_REQUEST_TOO_SOON(now) >> -/
def «patient_request_too_soon/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.patient_button_request) condNow)
    (Assert.DSLAnd.conj (e.PATIENT_REQUEST_NOT_TOO_SOON (instantOf (Get e.Patient_Bolus_Checker
    e.last_patient_bolus condNow))) (Assert.DSLLe.le (seconds condNow - realOf (Get
    e.Patient_Bolus_Checker e.MINIMUM_TIME_BETWEEN_BOLUS condNow)) (seconds (instantOf (Get
    e.Patient_Bolus_Checker e.last_patient_bolus condNow)))))

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `go.1`:  `assign bolus_allowed := false` does. -/
def «sem:go.1» (e : Env) (a : Occurrence) : Prop :=
  ((«go.1/W» e) (birth a) → (M_run e) (effectiveEnd a))

/-- What a performance `a` of `go`:  `first start; then assign bolus_allowed := false; then done;` does. -/
def «sem:go» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart (M_powerOn e) a a1 ∧ CarryDone (M_run e) a1 a ∧
    «sem:go.1» e a1

/-- What a performance `a` of `button.1`:  `accept AadlEvent via patient_button_request` does. -/
def «sem:button.1» (e : Env) (a : Occurrence) : Prop :=
  ((M_check_last_bolus_time e) (birth a) → (M_check_last_bolus_time e) (effectiveEnd a))

/-- What a performance `a` of `button`:  `first start; then accept AadlEvent via patient_button_request { @Assert{k=Assert` does. -/
def «sem:button» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart (M_check_last_bolus_time e) a a1 ∧ CarryDone (M_check_last_bolus_time e) a1 a ∧
    «sem:button.1» e a1

/-- What a performance `a` of `nottoosoon.2`:  `send new AadlEvent() via patient_request_not_too_soon` does. -/
def «sem:nottoosoon.2» (e : Env) (a : Occurrence) : Prop :=
  ((«nottoosoon.1/Q» e) (birth a) → («nottoosoon.1/Q» e) (effectiveEnd a)) ∧ Occurs e.patient_request_not_too_soon (effectiveEnd a)

/-- What a performance `a` of `nottoosoon.3`:  `assign last_patient_bolus := localClock.currentTime` does. -/
def «sem:nottoosoon.3» (e : Env) (a : Occurrence) : Prop :=
  ((«nottoosoon.3/W» e) (birth a) → («nottoosoon.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `nottoosoon.4`:  `assign bolus_allowed := true` does. -/
def «sem:nottoosoon.4» (e : Env) (a : Occurrence) : Prop :=
  ((«nottoosoon.4/W» e) (birth a) → («nottoosoon.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `nottoosoon`:  `first start; then send new AadlEvent() via patient_request_not_too_soon { @Asser` does. -/
def «sem:nottoosoon» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («nottoosoon.1/Q» e) a a1 ∧ Carry («nottoosoon.2/Q» e) a1 a2 ∧ Carry («nottoosoon.3/Q» e) a2 a3 ∧ CarryDone («nottoosoon.4/Q» e) a3 a ∧
    «sem:nottoosoon.2» e a1 ∧ «sem:nottoosoon.3» e a2 ∧ «sem:nottoosoon.4» e a3

/-- What a performance `a` of `overlimit.2`:  `send new AadlEvent() via bolus_withheld` does. -/
def «sem:overlimit.2» (e : Env) (a : Occurrence) : Prop :=
  ((«overlimit.1/Q» e) (birth a) → («overlimit.1/Q» e) (effectiveEnd a)) ∧ Occurs e.bolus_withheld (effectiveEnd a)

/-- What a performance `a` of `overlimit.3`:  `assign last_patient_bolus := localClock.currentTime` does. -/
def «sem:overlimit.3» (e : Env) (a : Occurrence) : Prop :=
  ((«nottoosoon.3/W» e) (birth a) → («nottoosoon.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `overlimit.4`:  `assign bolus_allowed := true` does. -/
def «sem:overlimit.4» (e : Env) (a : Occurrence) : Prop :=
  ((«nottoosoon.4/W» e) (birth a) → («nottoosoon.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `overlimit`:  `first start; then send new AadlEvent() via bolus_withheld { @Assert{k=AssertKind` does. -/
def «sem:overlimit» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 : Occurrence,
    CarryStart («overlimit.1/Q» e) a a1 ∧ Carry («nottoosoon.2/Q» e) a1 a2 ∧ Carry («nottoosoon.3/Q» e) a2 a3 ∧ CarryDone («nottoosoon.4/Q» e) a3 a ∧
    «sem:overlimit.2» e a1 ∧ «sem:overlimit.3» e a2 ∧ «sem:overlimit.4» e a3

/-- What a performance `a` of `toosoon.1`:  `send new AadlEvent() via patient_request_too_soon` does. -/
def «sem:toosoon.1» (e : Env) (a : Occurrence) : Prop :=
  ((«toosoon/P» e) (birth a) → («toosoon/P» e) (effectiveEnd a)) ∧ Occurs e.patient_request_too_soon (effectiveEnd a)

/-- What a performance `a` of `toosoon`:  `first start; then send new AadlEvent() via patient_request_too_soon; then done;` does. -/
def «sem:toosoon» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («toosoon/P» e) a a1 ∧ CarryDone (M_run e) a1 a ∧
    «sem:toosoon.1» e a1

/-- What a performance `a` of `quit_run`:  `first start; then accept AadlEvent via quit { @Assert{k=AssertKind::post; f="<< ` does. -/
def «sem:quit_run» (e : Env) (a : Occurrence) : Prop :=
  True

open PBC_2.Patient_Bolus_Checker.i in
section
theorem «tri:go.1» (e : Env) (a : Occurrence) (h : «sem:go.1» e a) :
    Triple (M_powerOn e) a (M_run e) :=
  reduce_assignment h (fun t h => («go.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:go» (e : Env) (a : Occurrence) (h : «sem:go» e a) :
    Triple (M_powerOn e) a (M_run e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:go.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:button.1» (e : Env) (a : Occurrence) (h : «sem:button.1» e a) :
    Triple (M_check_last_bolus_time e) a (M_check_last_bolus_time e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:button» (e : Env) (a : Occurrence) (h : «sem:button» e a) :
    Triple (M_check_last_bolus_time e) a (M_check_last_bolus_time e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:button.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:nottoosoon.2» (e : Env) (a : Occurrence) (h : «sem:nottoosoon.2» e a) :
    Triple («nottoosoon.1/Q» e) a («nottoosoon.2/Q» e) :=
  (reduce_send_event_port (M := («nottoosoon.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («nottoosoon.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:nottoosoon.3» (e : Env) (a : Occurrence) (h : «sem:nottoosoon.3» e a) :
    Triple («nottoosoon.2/Q» e) a («nottoosoon.3/Q» e) :=
  reduce_assignment h (fun t h => («nottoosoon.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:nottoosoon.4» (e : Env) (a : Occurrence) (h : «sem:nottoosoon.4» e a) :
    Triple («nottoosoon.3/Q» e) a («nottoosoon.4/Q» e) :=
  reduce_assignment h (fun t h => («nottoosoon.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:nottoosoon» (e : Env) (a : Occurrence) (h : «sem:nottoosoon» e a) :
    Triple («nottoosoon/P» e) a (M_run e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun t h => («nottoosoon.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)) hst
       (span_step (span_step (span_one («tri:nottoosoon.2» e a1 hs1)) hc1 («tri:nottoosoon.3» e a2 hs2)) hc2 («tri:nottoosoon.4» e a3 hs3))
       hd (fun t h => («nottoosoon.5» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:overlimit.2» (e : Env) (a : Occurrence) (h : «sem:overlimit.2» e a) :
    Triple («overlimit.1/Q» e) a («nottoosoon.2/Q» e) :=
  (reduce_send_event_port (M := («overlimit.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («overlimit.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:overlimit.3» (e : Env) (a : Occurrence) (h : «sem:overlimit.3» e a) :
    Triple («nottoosoon.2/Q» e) a («nottoosoon.3/Q» e) :=
  reduce_assignment h (fun t h => («overlimit.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:overlimit.4» (e : Env) (a : Occurrence) (h : «sem:overlimit.4» e a) :
    Triple («nottoosoon.3/Q» e) a («nottoosoon.4/Q» e) :=
  reduce_assignment h (fun t h => («overlimit.4.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:overlimit» (e : Env) (a : Occurrence) (h : «sem:overlimit» e a) :
    Triple («overlimit/P» e) a (M_run e) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     exact reduce_succession (fun t h => («overlimit.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)) hst
       (span_step (span_step (span_one («tri:overlimit.2» e a1 hs1)) hc1 («tri:overlimit.3» e a2 hs2)) hc2 («tri:overlimit.4» e a3 hs3))
       hd (fun t h => («overlimit.5» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:toosoon.1» (e : Env) (a : Occurrence) (h : «sem:toosoon.1» e a) :
    Triple («toosoon/P» e) a (M_run e) :=
  (reduce_send_event_port (M := («toosoon/P» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («toosoon.1.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:toosoon» (e : Env) (a : Occurrence) (h : «sem:toosoon» e a) :
    Triple («toosoon/P» e) a (M_run e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:toosoon.1» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:quit_run» (e : Env) (a : Occurrence) (h : «sem:quit_run» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

/-! ### Reaching each send:  a performance of each node above it, its P true when it starts,
sends, with the port's guaranty true when the send starts -/

theorem «out:nottoosoon.2@nottoosoon.2» (e : Env) (a : Occurrence) (h : «sem:nottoosoon.2» e a) (hP : («nottoosoon.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.patient_request_not_too_soon (effectiveEnd snd) ∧ («patient_request_not_too_soon/M» e) (birth snd) :=
  ⟨a, h.2, («nottoosoon.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:nottoosoon.2@nottoosoon» (e : Env) (a : Occurrence) (h : «sem:nottoosoon» e a) (hP : («nottoosoon/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.patient_request_not_too_soon (effectiveEnd snd) ∧ («patient_request_not_too_soon/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst ((fun t h => («nottoosoon.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)) _ hP)
     exact «out:nottoosoon.2@nottoosoon.2» e a1 hs1 p1

theorem «out:overlimit.2@overlimit.2» (e : Env) (a : Occurrence) (h : «sem:overlimit.2» e a) (hP : («overlimit.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.bolus_withheld (effectiveEnd snd) ∧ («bolus_withheld/M» e) (birth snd) :=
  ⟨a, h.2, («overlimit.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:overlimit.2@overlimit» (e : Env) (a : Occurrence) (h : «sem:overlimit» e a) (hP : («overlimit/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.bolus_withheld (effectiveEnd snd) ∧ («bolus_withheld/M» e) (birth snd) :=
  by obtain ⟨a1, a2, a3, hst, hc1, hc2, hd, hs1, hs2, hs3⟩ := h
     have p1 := hst ((fun t h => («overlimit.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)) _ hP)
     exact «out:overlimit.2@overlimit.2» e a1 hs1 p1

theorem «out:toosoon.1@toosoon.1» (e : Env) (a : Occurrence) (h : «sem:toosoon.1» e a) (hP : («toosoon/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.patient_request_too_soon (effectiveEnd snd) ∧ («patient_request_too_soon/M» e) (birth snd) :=
  ⟨a, h.2, («toosoon.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:toosoon.1@toosoon» (e : Env) (a : Occurrence) (h : «sem:toosoon» e a) (hP : («toosoon/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.patient_request_too_soon (effectiveEnd snd) ∧ («patient_request_too_soon/M» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst hP
     exact «out:toosoon.1@toosoon.1» e a1 hs1 p1

end

/-! ## Its state machine -/

inductive State | powerOn | run | check_last_bolus_time | done_

inductive Trans
  | go
  | button
  | nottoosoon
  | overlimit
  | toosoon
  | quit_run

def assertion (e : Env) : State → Condition
  | .powerOn => (M_powerOn e)
  | .run => (M_run e)
  | .check_last_bolus_time => (M_check_last_bolus_time e)
  | .done_ => (fun _ => True)

def source : Trans → State
  | .go => .powerOn
  | .button => .run
  | .nottoosoon => .check_last_bolus_time
  | .overlimit => .check_last_bolus_time
  | .toosoon => .check_last_bolus_time
  | .quit_run => .run

def target : Trans → State
  | .go => .run
  | .button => .check_last_bolus_time
  | .nottoosoon => .run
  | .overlimit => .run
  | .toosoon => .run
  | .quit_run => .done_

def condition (e : Env) : Trans → Occurrence → Condition
  | .go, _ => (fun _ => True)
  | .button, o => (X_button e o)
  | .nottoosoon, _ => (X_nottoosoon e)
  | .overlimit, _ => (X_overlimit e)
  | .toosoon, _ => (X_toosoon e)
  | .quit_run, o => (X_quit_run e o)

def complete : State → Prop
  | .powerOn => False
  | .run => True
  | .check_last_bolus_time => False
  | .done_ => False

def execution : State → Prop
  | .powerOn => True
  | .run => False
  | .check_last_bolus_time => True
  | .done_ => False

/-- What a performance `a` of each transition does:  its effect `eff`, what its precondition
gives at the dispatch carried to `eff`'s start, and what each of `eff`'s actions does. -/
def performs (e : Env) : Trans → Occurrence → Occurrence → Prop
  | .go, _, a => ∃ eff : Occurrence, CarryTest (M_powerOn e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:go» e eff
  | .button, _, a => ∃ eff : Occurrence, CarryTest (M_check_last_bolus_time e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:button» e eff
  | .nottoosoon, _, a => ∃ eff : Occurrence, CarryTest («nottoosoon/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:nottoosoon» e eff
  | .overlimit, _, a => ∃ eff : Occurrence, CarryTest («overlimit/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:overlimit» e eff
  | .toosoon, _, a => ∃ eff : Occurrence, CarryTest («toosoon/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:toosoon» e eff
  | .quit_run, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:quit_run» e eff

/-- Patient_Bolus_Checker.i's state machine as `PO.Machine` sees it. -/
def machine (e : Env) : Machine where
  State := State
  Trans := Trans
  assertion := assertion e
  dispatch := assertion e
  invariant := (Inv e)
  complete := complete
  execution := execution
  source := source
  target := target
  condition := condition e
  performs := performs e

/-! ## Its VCs, from its obligations -/

open PBC_2.Patient_Bolus_Checker.i in
theorem vc_transition (e : Env) (τ : Trans) (o a : Occurrence) (hp : performs e τ o a) :
    Triple ((machine e).pre τ o) a (assertion e (target τ)) := by
  cases τ
  · -- go:  powerOn -> run
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.go o t → (M_powerOn e) t := fun t h => h.1
    exact fun hP => he ▸ «tri:go» e eff hs (hc (hpre _ hP))
  · -- button:  run -> check_last_bolus_time
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.button o t → (M_check_last_bolus_time e) t := fun t h => («button.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:button» e eff hs (hc (hpre _ hP))
  · -- nottoosoon:  check_last_bolus_time -> run
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.nottoosoon o t → («nottoosoon/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:nottoosoon» e eff hs (hc (hpre _ hP))
  · -- overlimit:  check_last_bolus_time -> run
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.overlimit o t → («overlimit/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:overlimit» e eff hs (hc (hpre _ hP))
  · -- toosoon:  check_last_bolus_time -> run
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.toosoon o t → («toosoon/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:toosoon» e eff hs (hc (hpre _ hP))
  · -- quit_run:  run -> done_
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.quit_run o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:quit_run» e eff hs (hc (hpre _ hP))

open PBC_2.Patient_Bolus_Checker.i in
/-- Patient_Bolus_Checker.i's verification conditions hold. -/
theorem vcs (e : Env) : VCs (machine e) where
  transition τ o a hp := vc_transition e τ o a hp
  invariant s hs t hM := by
    cases s
    · exact hs.elim
    · exact (run_invariant _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
    · exact hs.elim
    · exact hs.elim
  serban s hs t hM := by
    cases s
    · exact ⟨.go, rfl, fun _ => trivial⟩
    · exact hs.elim
    · have h : («check_last_bolus_time/serban» e) t := (check_last_bolus_time_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h | h
      · exact ⟨.nottoosoon, rfl, fun _ => h⟩
      · exact ⟨.overlimit, rfl, fun _ => h⟩
      · exact ⟨.toosoon, rfl, fun _ => h⟩
    · exact hs.elim

/-- **Patient_Bolus_Checker.i is correct.**  Every run of its state machine (`PO.Run`) that starts in `powerOn`
with its assertion true is correct (`PO.Correct`). -/
theorem PBC_correct (e : Env) {n : ℕ} (r : Run (machine e) n)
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

open PBC_2.Patient_Bolus_Checker.i in
/-- Whenever `nottoosoon` is taken, its send `nottoosoon.2` via `patient_request_not_too_soon` is performed, with `patient_request_not_too_soon`'s guaranty true when it starts. -/
theorem «sends:nottoosoon.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.nottoosoon) :
    ∃ snd : Occurrence, Occurs e.patient_request_not_too_soon (effectiveEnd snd) ∧ («patient_request_not_too_soon/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PBC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.nottoosoon (r.stateOcc i) t → («nottoosoon/P» e) t := fun t h => h
  exact «out:nottoosoon.2@nottoosoon» e eff hs (hc (hpre _ hP))

open PBC_2.Patient_Bolus_Checker.i in
/-- Whenever `overlimit` is taken, its send `overlimit.2` via `bolus_withheld` is performed, with `bolus_withheld`'s guaranty true when it starts. -/
theorem «sends:overlimit.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.overlimit) :
    ∃ snd : Occurrence, Occurs e.bolus_withheld (effectiveEnd snd) ∧ («bolus_withheld/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PBC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.overlimit (r.stateOcc i) t → («overlimit/P» e) t := fun t h => h
  exact «out:overlimit.2@overlimit» e eff hs (hc (hpre _ hP))

open PBC_2.Patient_Bolus_Checker.i in
/-- Whenever `toosoon` is taken, its send `toosoon.1` via `patient_request_too_soon` is performed, with `patient_request_too_soon`'s guaranty true when it starts. -/
theorem «sends:toosoon.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.toosoon) :
    ∃ snd : Occurrence, Occurs e.patient_request_too_soon (effectiveEnd snd) ∧ («patient_request_too_soon/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PBC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.toosoon (r.stateOcc i) t → («toosoon/P» e) t := fun t h => h
  exact «out:toosoon.1@toosoon» e eff hs (hc (hpre _ hP))

end PBC
