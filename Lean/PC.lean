import PO
import PC_2
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-!
# PC:  Prescription_Checker.i is correct

Written by the SFS Proof Assistant's `Correct.py` from `PC_0.po` .. `PC_2.po`, its obligations
proved in `PC_2.lean`:  regenerate it, rather than edit it, when they change.

- `machine`:  Prescription_Checker.i's state machine as `PO.Machine` sees it:  10 states, 5 of them complete,
  and 20 transitions;
- `vc_transition`:  each transition's VC from its obligations, each rule of its reduction one of
  `PO`'s or `SFS`'s soundness lemmas, the semantics of each action of its effect what the
  transition's performance does (`performs`);  what its precondition gives is taken at the
  dispatch, where its `NoneSince` holds, and only that is carried into the effect;
- `vcs`:  with each complete state's invariant VC and each Serban's theorem;
- `PC_correct`:  every run of it that starts in `powerOn` is correct (`PO.machine_correct`).

Each condition is the term `cond%` elaborates its formula to, read back from Lean, so that
`po_apply` unifies it with the obligations' theorems.
-/

namespace PC

-- `cond%` reads the formula language's `if` with `Classical.propDecidable`
attribute [local instance 10000] Classical.propDecidable

/-- Prescription_Checker.i's features, as its obligations bind them, and its assumptions (VCgen's, every
obligation's `A`), which hold at every instant. -/
structure Env where
  the_drug_record : Occurrence
  drug_not_in_library : Occurrence
  confirm_soft_limit_exception : Occurrence
  reject_soft_limit_exception : Occurrence
  myRx : KerML.Root.Element
  vtbi_feature : KerML.Root.Element
  Prescription_Checker : Occurrence
  myDrugRecord : KerML.Root.Element
  vtbi_lower_hard : KerML.Root.Element
  vtbi_upper_hard : KerML.Root.Element
  basal_flow_rate : KerML.Root.Element
  basal_rate_lower_hard : KerML.Root.Element
  basal_rate_upper_hard : KerML.Root.Element
  patient_bolus_rate_feature : KerML.Root.Element
  patient_bolus_rate_upper_hard : KerML.Root.Element
  HARD_LIMIT_VIOLATED : KerML.Root.Element
  iPCA_Assertions : Occurrence
  RxOKAY : KerML.Root.Element
  code : KerML.Root.Element
  drug_name : KerML.Root.Element
  name : KerML.Root.Element
  concentration : KerML.Root.Element
  CLINICIAN_APPROVED_SOFT_LIMIT : KerML.Root.Element
  vtbi_lower_soft : KerML.Root.Element
  vtbi_upper_soft : KerML.Root.Element
  basal_rate_lower_soft : KerML.Root.Element
  basal_rate_upper_soft : KerML.Root.Element
  patient_bolus_rate_upper_soft : KerML.Root.Element
  SQUARE_BOLUS_RATE : KerML.Root.Element
  square_bolus_rate_typical : KerML.Root.Element
  PATIENT_BOLUS_RATE : KerML.Root.Element
  MAX_DRUG_PER_HOUR : KerML.Root.Element
  max_drug_per_hour_feature : KerML.Root.Element
  BASAL_RATE : KerML.Root.Element
  PRESCRIBED_VTBI : KerML.Root.Element
  MINIMUM_TIME_BETWEEN_BOLUS : KerML.Root.Element
  minimum_time_between_bolus_feature : KerML.Root.Element
  itm : KerML.Root.Element
  value : KerML.Root.Element
  prescription : Occurrence
  DRUG_CODE : KerML.Root.Element
  Drug_Library_Size : KerML.Root.Element
  iPCA_Properties : Occurrence
  DRUG_LIBRARY : KerML.Root.Element
  records : KerML.Root.Element
  PATIENT_PRESCRIPTION : KerML.Root.Element
  check_prescription : Occurrence
  quit : Occurrence
  incomingBuffer : KerML.Root.Element
  elements : KerML.Root.Element
  long_pause : Occurrence
  get_drug_record : Occurrence
  vtbi : Occurrence
  square_bolus_rate : Occurrence
  max_drug_per_hour : Occurrence
  patient_bolus_rate : Occurrence
  basal_rate : Occurrence
  minimum_time_between_bolus : Occurrence
  hard_limit_violated : Occurrence
  prescription_okay : Occurrence
  soft_limit_warning : Occurrence
  assume : ∀ condNow : Time,
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    Prescription_Checker myDrugRecord vtbi_lower_hard condNow)) (realOf (GetIn Prescription_Checker
    myRx vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    Prescription_Checker myRx vtbi_feature condNow)) (realOf (GetIn Prescription_Checker
    myDrugRecord vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    Prescription_Checker myDrugRecord basal_rate_lower_hard condNow)) (realOf (GetIn
    Prescription_Checker myRx basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn Prescription_Checker myRx basal_flow_rate condNow)) (realOf (GetIn
    Prescription_Checker myDrugRecord basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf
    (GetIn Prescription_Checker myRx patient_bolus_rate_feature condNow)) (realOf (GetIn
    Prescription_Checker myDrugRecord patient_bolus_rate_upper_hard condNow))))))) → Assert.DSLEq.eq
    (Get iPCA_Assertions HARD_LIMIT_VIOLATED condNow) trueItem) (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get iPCA_Assertions RxOKAY condNow) trueItem →
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn Prescription_Checker myRx code
    condNow) (GetIn Prescription_Checker myDrugRecord code condNow)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn Prescription_Checker myRx drug_name condNow) (GetIn Prescription_Checker
    myDrugRecord name condNow)) (Assert.DSLEq.eq (GetIn Prescription_Checker myRx concentration
    condNow) (GetIn Prescription_Checker myDrugRecord concentration condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    Prescription_Checker myDrugRecord vtbi_lower_hard condNow)) (realOf (GetIn Prescription_Checker
    myRx vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    Prescription_Checker myRx vtbi_feature condNow)) (realOf (GetIn Prescription_Checker
    myDrugRecord vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    Prescription_Checker myDrugRecord basal_rate_lower_hard condNow)) (realOf (GetIn
    Prescription_Checker myRx basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn Prescription_Checker myRx basal_flow_rate condNow)) (realOf (GetIn
    Prescription_Checker myDrugRecord basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf
    (GetIn Prescription_Checker myRx patient_bolus_rate_feature condNow)) (realOf (GetIn
    Prescription_Checker myDrugRecord patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions CLINICIAN_APPROVED_SOFT_LIMIT condNow)
    trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf
    (GetIn Prescription_Checker myDrugRecord vtbi_lower_soft condNow)) (realOf (GetIn
    Prescription_Checker myRx vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf
    (GetIn Prescription_Checker myRx vtbi_feature condNow)) (realOf (GetIn Prescription_Checker
    myDrugRecord vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    Prescription_Checker myDrugRecord basal_rate_lower_soft condNow)) (realOf (GetIn
    Prescription_Checker myRx basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn Prescription_Checker myRx basal_flow_rate condNow)) (realOf (GetIn
    Prescription_Checker myDrugRecord basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf
    (GetIn Prescription_Checker myRx patient_bolus_rate_feature condNow)) (realOf (GetIn
    Prescription_Checker myDrugRecord patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn Prescription_Checker myRx code
    condNow) (GetIn Prescription_Checker myDrugRecord code condNow)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn Prescription_Checker myRx drug_name condNow) (GetIn Prescription_Checker
    myDrugRecord name condNow)) (Assert.DSLEq.eq (GetIn Prescription_Checker myRx concentration
    condNow) (GetIn Prescription_Checker myDrugRecord concentration condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    Prescription_Checker myDrugRecord vtbi_lower_hard condNow)) (realOf (GetIn Prescription_Checker
    myRx vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    Prescription_Checker myRx vtbi_feature condNow)) (realOf (GetIn Prescription_Checker
    myDrugRecord vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    Prescription_Checker myDrugRecord basal_rate_lower_hard condNow)) (realOf (GetIn
    Prescription_Checker myRx basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn Prescription_Checker myRx basal_flow_rate condNow)) (realOf (GetIn
    Prescription_Checker myDrugRecord basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf
    (GetIn Prescription_Checker myRx patient_bolus_rate_feature condNow)) (realOf (GetIn
    Prescription_Checker myDrugRecord patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get iPCA_Assertions CLINICIAN_APPROVED_SOFT_LIMIT condNow)
    trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf
    (GetIn Prescription_Checker myDrugRecord vtbi_lower_soft condNow)) (realOf (GetIn
    Prescription_Checker myRx vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf
    (GetIn Prescription_Checker myRx vtbi_feature condNow)) (realOf (GetIn Prescription_Checker
    myDrugRecord vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    Prescription_Checker myDrugRecord basal_rate_lower_soft condNow)) (realOf (GetIn
    Prescription_Checker myRx basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn Prescription_Checker myRx basal_flow_rate condNow)) (realOf (GetIn
    Prescription_Checker myDrugRecord basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf
    (GetIn Prescription_Checker myRx patient_bolus_rate_feature condNow)) (realOf (GetIn
    Prescription_Checker myDrugRecord patient_bolus_rate_upper_soft condNow))))))))))) →
    Assert.DSLEq.eq (Get iPCA_Assertions RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get iPCA_Assertions SQUARE_BOLUS_RATE condNow) (GetIn
    Prescription_Checker myDrugRecord square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get iPCA_Assertions PATIENT_BOLUS_RATE condNow) (GetIn Prescription_Checker
    myRx patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    iPCA_Assertions MAX_DRUG_PER_HOUR condNow) (GetIn Prescription_Checker myRx
    max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get iPCA_Assertions
    BASAL_RATE condNow) (GetIn Prescription_Checker myRx basal_flow_rate condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get iPCA_Assertions PRESCRIBED_VTBI condNow) (GetIn
    Prescription_Checker myRx vtbi_feature condNow)) (Assert.DSLEq.eq (Get iPCA_Assertions
    MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn Prescription_Checker myRx
    minimum_time_between_bolus_feature condNow))))))) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (interpValAt (featureAccess (featureAccess (featureAccess prescription itm) value) code).valueAt
    condNow) (Get iPCA_Assertions DRUG_CODE condNow)) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond the_drug_record) condNow → Assert.DSLEq.eq (interpValAt (featureAccess
    (featureAccess (featureAccess the_drug_record itm) value) code).valueAt condNow) (Get
    iPCA_Assertions DRUG_CODE condNow)) (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    drug_not_in_library) condNow → Assert.DSLNot.neg (∃ (j : ℕ), Assert.DSLAnd.conj (Assert.DSLLt.lt
    j (valNat (Get iPCA_Properties Drug_Library_Size condNow))) (Assert.DSLEq.eq (seqIndex (seqAt
    (featureAccess (featureAccess (featureAccess iPCA_Assertions DRUG_LIBRARY) records) code)
    condNow) (j + (1 : ℕ))) (Get iPCA_Assertions DRUG_CODE condNow)))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond confirm_soft_limit_exception) condNow → Assert.DSLEq.eq (Get
    iPCA_Assertions CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond reject_soft_limit_exception) condNow → Assert.DSLEq.eq (Get
    iPCA_Assertions CLINICIAN_APPROVED_SOFT_LIMIT condNow) falseItem) (Assert.DSLEq.eq (GetIn
    prescription itm value condNow) (Get iPCA_Assertions PATIENT_PRESCRIPTION condNow)))))))))

/-! ## Its conditions, as `cond%` elaborates them -/

/-- `oksoft`'s frame:  the conjuncts of its P no branch writes. -/
def «oksoft/F» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.drug_name condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow))
    (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.concentration condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.code condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.Prescription_Checker e.myRx e.drug_name condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.concentration condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_lower_hard
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.drug_name condNow)
    (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.concentration condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_RATE condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.Prescription_Checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.Prescription_Checker e.myRx
    e.minimum_time_between_bolus_feature condNow)))))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft
    condNow)))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_lower_soft condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate
    condNow)))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate
    condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_soft
    condNow)))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))

/-- `yessoft.2`'s frame:  the conjuncts of its P no branch writes. -/
def «yessoft.2/F» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow)))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.code condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.Prescription_Checker e.myRx e.drug_name condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.concentration condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.drug_name condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow))
    (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.concentration condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.drug_name condNow)
    (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.concentration condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_RATE condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.Prescription_Checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.Prescription_Checker e.myRx
    e.minimum_time_between_bolus_feature condNow))))))) (interpAt (Assert.DSLCond.toCond
    e.confirm_soft_limit_exception) condNow)))))

/-- `M_BadRx`:  << NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) or not Rx_VALID() or HARD_LIMIT_VIOLATED() or (SOFT_LIMIT_VIOLATED() and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false) >> -/
def M_BadRx (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLNot.neg (∃ (j : ℕ), Assert.DSLAnd.conj (Assert.DSLLt.lt j (valNat
    (Get e.iPCA_Properties e.Drug_Library_Size condNow))) (Assert.DSLEq.eq (seqIndex (seqAt
    (featureAccess (featureAccess (featureAccess e.iPCA_Assertions e.DRUG_LIBRARY) e.records)
    e.code) condNow) (j + (1 : ℕ))) (Get e.iPCA_Assertions e.DRUG_CODE condNow))))
    (Assert.DSLOr.disj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.drug_name condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow))
    (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.concentration condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.concentration condNow))))) (Assert.DSLOr.disj
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow))))))))
    (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow)))))))) (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) falseItem))))

/-- `M_RxValid`:  << Rx_VALID() >> -/
def M_RxValid (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.code condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.Prescription_Checker e.myRx e.drug_name condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.concentration condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.concentration condNow)))

/-- `M_HardLimitsMet`:  << Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV() and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >> -/
def M_HardLimitsMet (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.drug_name condNow)
    (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.concentration condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY
    condNow) trueItem → Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.drug_name condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow))
    (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.concentration condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.drug_name condNow)
    (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.concentration condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_RATE condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.Prescription_Checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.Prescription_Checker e.myRx
    e.minimum_time_between_bolus_feature condNow)))))))))

/-- `M_OutputRx`:  << Rx_APPROVED() >> -/
def M_OutputRx (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.drug_name condNow)
    (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.concentration condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow)))))))))))

/-- `M_SoftLimit`:  << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >> -/
def M_SoftLimit (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow)))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.code condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.Prescription_Checker e.myRx e.drug_name condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.concentration condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.drug_name condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow))
    (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.concentration condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.drug_name condNow)
    (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.concentration condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn
    e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn
    e.Prescription_Checker e.myRx e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.Prescription_Checker
    e.myRx e.basal_flow_rate condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.PRESCRIBED_VTBI condNow) (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow))
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn
    e.Prescription_Checker e.myRx e.minimum_time_between_bolus_feature condNow))))))))))

/-- `check`s guard. -/
def X_check (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.code condNow)) (Assert.DSLEq.eq
    (GetIn e.Prescription_Checker e.myRx e.drug_name condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.name condNow))) (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.concentration condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.concentration condNow))

/-- `badrx`s guard. -/
def X_badrx (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.code condNow)) (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.drug_name condNow)
    (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow))) (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.concentration condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.concentration condNow)))

/-- `okhard`s guard. -/
def X_okhard (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_hard condNow)))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.basal_rate_upper_hard condNow)))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))

/-- `badhard`s guard. -/
def X_badhard (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard condNow))))
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow))))
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow))
    (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_hard condNow))))
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature
    condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard
    condNow))))

/-- `oksoft`s guard. -/
def X_oksoft (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_soft condNow)))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.basal_rate_upper_soft condNow)))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow)))

/-- `badsoft`s guard. -/
def X_badsoft (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.vtbi_lower_soft condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft condNow))))
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow))))
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow))
    (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_soft condNow))))
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature
    condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_soft
    condNow))))

/-- `getrx`'s condition (its source's occurrence `o`). -/
def X_getrx (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.check_prescription)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.check_prescription e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.check_prescription) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.check_prescription e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.confirm_soft_limit_exception) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.confirm_soft_limit_exception e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.reject_soft_limit_exception) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.reject_soft_limit_exception e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))

/-- `getdr`'s condition (its source's occurrence `o`). -/
def X_getdr (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.the_drug_record)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.the_drug_record e.incomingBuffer e.elements
    condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.the_drug_record) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.the_drug_record e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u))))))

/-- `dnil`'s condition (its source's occurrence `o`). -/
def X_dnil (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library)
    condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer
    e.elements condNow))) (∀ u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.the_drug_record) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.the_drug_record e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.drug_not_in_library) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.drug_not_in_library e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u))))))

/-- `yessoft`'s condition (its source's occurrence `o`). -/
def X_yessoft (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.confirm_soft_limit_exception) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.confirm_soft_limit_exception e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.confirm_soft_limit_exception) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.confirm_soft_limit_exception e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.reject_soft_limit_exception) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.reject_soft_limit_exception e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))

/-- `nosoft`'s condition (its source's occurrence `o`). -/
def X_nosoft (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.reject_soft_limit_exception) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.reject_soft_limit_exception e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.confirm_soft_limit_exception) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.confirm_soft_limit_exception e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.reject_soft_limit_exception) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.reject_soft_limit_exception e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))

/-- `inactive`'s condition (its source's occurrence `o`). -/
def X_inactive (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) condNow)
    (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements condNow))) (∀
    u ∈ Set.Ico (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.confirm_soft_limit_exception) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.confirm_soft_limit_exception e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.reject_soft_limit_exception) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.reject_soft_limit_exception e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.quit
    e.incomingBuffer e.elements u)))))))

/-- `late_confirm`'s condition (its source's occurrence `o`). -/
def X_late_confirm (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.confirm_soft_limit_exception) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.confirm_soft_limit_exception e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.check_prescription) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.check_prescription e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.confirm_soft_limit_exception) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.confirm_soft_limit_exception e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.reject_soft_limit_exception) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.reject_soft_limit_exception e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.quit
    e.incomingBuffer e.elements u)))))))

/-- `late_reject`'s condition (its source's occurrence `o`). -/
def X_late_reject (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.reject_soft_limit_exception) condNow) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.reject_soft_limit_exception e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico (birth o)
    condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.check_prescription) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.check_prescription e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.confirm_soft_limit_exception) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.confirm_soft_limit_exception e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.reject_soft_limit_exception) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.reject_soft_limit_exception e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.quit
    e.incomingBuffer e.elements u)))))))

/-- `quit_WaitForRx`'s condition (its source's occurrence `o`). -/
def X_quit_WaitForRx (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) condNow) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.quit e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico
    (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.check_prescription) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.check_prescription e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.confirm_soft_limit_exception) u) (∃ (v : Item),
    Assert.DSLMem.mem v (GetIn e.confirm_soft_limit_exception e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.reject_soft_limit_exception) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.reject_soft_limit_exception e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.quit
    e.incomingBuffer e.elements u)))))))

/-- `quit_GettingDrugRecord`'s condition (its source's occurrence `o`). -/
def X_quit_GettingDrugRecord (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) condNow) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.quit e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico
    (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.the_drug_record) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn
    e.the_drug_record e.incomingBuffer e.elements u))) (Assert.DSLOr.disj (Assert.DSLAnd.conj
    (interpAt (Assert.DSLCond.toCond e.drug_not_in_library) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.drug_not_in_library e.incomingBuffer e.elements u))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.quit
    e.incomingBuffer e.elements u))))))

/-- `quit_OutputRx`'s condition (its source's occurrence `o`). -/
def X_quit_OutputRx (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) condNow) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.quit e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico
    (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.quit) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.quit e.incomingBuffer e.elements u))))

/-- `quit_SoftLimit`'s condition (its source's occurrence `o`). -/
def X_quit_SoftLimit (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) condNow) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.quit e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico
    (birth o) condNow, Assert.DSLNot.neg (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.confirm_soft_limit_exception) u) (∃ (v : Item), Assert.DSLMem.mem v
    (GetIn e.confirm_soft_limit_exception e.incomingBuffer e.elements u))) (Assert.DSLOr.disj
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.reject_soft_limit_exception) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.reject_soft_limit_exception e.incomingBuffer e.elements u)))
    (Assert.DSLOr.disj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.long_pause) u) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.long_pause e.incomingBuffer e.elements u)))
    (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) u) (∃ (v : Item), Assert.DSLMem.mem
    v (GetIn e.quit e.incomingBuffer e.elements u)))))))

/-- `quit_BadRx`'s condition (its source's occurrence `o`). -/
def X_quit_BadRx (e : Env) (o : Occurrence) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond e.quit) condNow) (∃ (v :
    Item), Assert.DSLMem.mem v (GetIn e.quit e.incomingBuffer e.elements condNow))) (∀ u ∈ Set.Ico
    (birth o) condNow, Assert.DSLNot.neg (Assert.DSLAnd.conj (interpAt (Assert.DSLCond.toCond
    e.quit) u) (∃ (v : Item), Assert.DSLMem.mem v (GetIn e.quit e.incomingBuffer e.elements u))))

/-- `CheckRx/serban`:  << (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]) and (I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]])) and (I[[Prescription_Checker::myRx::concentration,now]] = I[[Prescription_Checker::myDrugRecord: ... >> -/
def «CheckRx/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.code condNow)) (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.drug_name condNow)
    (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow))) (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.concentration condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.concentration condNow))) (Assert.DSLNot.neg (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.code condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.code condNow)) (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.drug_name condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.name condNow))) (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.concentration condNow)
    (GetIn e.Prescription_Checker e.myDrugRecord e.concentration condNow))))

/-- `RxValid/serban`:  << (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >= realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])) and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <= realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]]))) and (realOf(I[[Prescription_Checker::myRx:: ... >> -/
def «RxValid/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard condNow))))
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow))))
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow))
    (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_hard condNow))))
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature
    condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard
    condNow)))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard condNow))))
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow))))
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow))
    (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_hard condNow))))
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature
    condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard
    condNow)))))

/-- `HardLimitsMet/serban`:  << (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >= realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])) and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <= realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]]))) and (realOf(I[[Prescription_Checker::myRx:: ... >> -/
def «HardLimitsMet/serban» (e : Env) : Condition := fun condNow =>
    Assert.DSLOr.disj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.vtbi_lower_soft condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft condNow))))
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow))))
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow))
    (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_soft condNow))))
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature
    condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_soft
    condNow)))) (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.vtbi_lower_soft condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft condNow))))
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow))))
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow))
    (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_soft condNow))))
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature
    condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_soft
    condNow)))))

/-- `getrx.1/Q`:  << check_prescription@now >> -/
def «getrx.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.check_prescription) condNow

/-- `getrx.2/Q`:  << AXIOM_Rx_DRUG_CODE() >> -/
def «getrx.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.code condNow) (Get e.iPCA_Assertions
    e.DRUG_CODE condNow)

/-- `getrx.2/W`:  << (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]) >> -/
def «getrx.2/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (interpValAt (featureAccess (featureAccess (featureAccess e.prescription e.itm)
    e.value) e.code).valueAt condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow)

/-- `getrx.3/Q`:  << AXIOM_Rx_DRUG_CODE() and I[[get_drug_record::itm::value,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >> -/
def «getrx.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.code condNow) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLEq.eq (GetIn e.get_drug_record e.itm e.value
    condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow))

/-- `getrx.3/W`:  << AXIOM_Rx_DRUG_CODE() and I[[Prescription_Checker::myRx::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >> -/
def «getrx.3/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.code condNow) (Get
    e.iPCA_Assertions e.DRUG_CODE condNow)) (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.code condNow) (Get e.iPCA_Assertions e.DRUG_CODE condNow))

/-- `dnil.1/Q`:  << drug_not_in_library@now >> -/
def «dnil.1/Q» (e : Env) : Condition := fun condNow =>
    interpAt (Assert.DSLCond.toCond e.drug_not_in_library) condNow

/-- `badhard/P`:  << Rx_VALID() and (not (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >= realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])) and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <= realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]]))) and (realOf(I[[Prescrip ... >> -/
def «badhard/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.drug_name condNow)
    (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.concentration condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLNot.neg (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_hard condNow)))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.basal_rate_upper_hard condNow)))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))

/-- `badhard.1/Q`:  << HARD_LIMIT_VIOLATED() >> -/
def «badhard.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))

/-- `oksoft/P`:  << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV() and AXIOM_Rx_IS_INTENDED_PRESCRIPTION()) and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >= realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])) and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <= realOf ... >> -/
def «oksoft/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.drug_name condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow))
    (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.concentration condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.code condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.Prescription_Checker e.myRx e.drug_name condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.concentration condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_lower_hard
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.drug_name condNow)
    (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.concentration condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_RATE condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.Prescription_Checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.Prescription_Checker e.myRx
    e.minimum_time_between_bolus_feature condNow)))))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft
    condNow)))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_lower_soft condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate
    condNow)))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate
    condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_soft
    condNow)))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))

/-- `oksoft.2/Q`:  << I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >> -/
def «oksoft.2/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.vtbi e.itm e.value condNow) (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow)

/-- `oksoft.2.1/W`:  << I[[Prescription_Checker::myRx::vtbi,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >> -/
def «oksoft.2.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow) (Get
    e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)

/-- `oksoft.3/Q`:  << I[[square_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >> -/
def «oksoft.3/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.square_bolus_rate e.itm e.value condNow) (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_RATE condNow)

/-- `oksoft.3.1/W`:  << I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]] = I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >> -/
def «oksoft.3.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myDrugRecord e.square_bolus_rate_typical
    condNow) (Get e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow)

/-- `oksoft.4/Q`:  << I[[max_drug_per_hour::itm::value,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >> -/
def «oksoft.4/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.max_drug_per_hour e.itm e.value condNow) (Get e.iPCA_Assertions
    e.MAX_DRUG_PER_HOUR condNow)

/-- `oksoft.4.1/W`:  << I[[Prescription_Checker::myRx::max_drug_per_hour,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >> -/
def «oksoft.4.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.max_drug_per_hour_feature condNow) (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow)

/-- `oksoft.5/Q`:  << I[[patient_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] >> -/
def «oksoft.5/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.patient_bolus_rate e.itm e.value condNow) (Get e.iPCA_Assertions
    e.PATIENT_BOLUS_RATE condNow)

/-- `oksoft.5.1/W`:  << I[[Prescription_Checker::myRx::patient_bolus_rate,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] >> -/
def «oksoft.5.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow) (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow)

/-- `oksoft.6/Q`:  << I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]] >> -/
def «oksoft.6/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.basal_rate e.itm e.value condNow) (Get e.iPCA_Assertions e.BASAL_RATE
    condNow)

/-- `oksoft.6.1/W`:  << I[[Prescription_Checker::myRx::basal_flow_rate,now]] = I[[iPCA_Assertions::BASAL_RATE,now]] >> -/
def «oksoft.6.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow) (Get
    e.iPCA_Assertions e.BASAL_RATE condNow)

/-- `oksoft.7/Q`:  << realOf(I[[minimum_time_between_bolus::itm::value,now]]) = realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >> -/
def «oksoft.7/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (realOf (GetIn e.minimum_time_between_bolus e.itm e.value condNow)) (realOf (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow))

/-- `oksoft.7.1/W`:  << realOf(I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]) = realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >> -/
def «oksoft.7.1/W» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (realOf (GetIn e.Prescription_Checker e.myRx
    e.minimum_time_between_bolus_feature condNow)) (realOf (Get e.iPCA_Assertions
    e.MINIMUM_TIME_BETWEEN_BOLUS condNow))

/-- `oksoft.8/P`:  << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV() and AXIOM_Rx_IS_INTENDED_PRESCRIPTION()) and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >= realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])) and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <= realOf ... >> -/
def «oksoft.8/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.drug_name condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow))
    (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.concentration condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.code condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.Prescription_Checker e.myRx e.drug_name condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.concentration condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_lower_hard
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.drug_name condNow)
    (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.concentration condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_RATE condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.Prescription_Checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.Prescription_Checker e.myRx
    e.minimum_time_between_bolus_feature condNow)))))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_soft condNow)))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.basal_rate_upper_soft condNow)))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.vtbi e.itm e.value condNow) (Get e.iPCA_Assertions
    e.PRESCRIBED_VTBI condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.square_bolus_rate
    e.itm e.value condNow) (Get e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn e.max_drug_per_hour e.itm e.value condNow) (Get e.iPCA_Assertions
    e.MAX_DRUG_PER_HOUR condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.patient_bolus_rate
    e.itm e.value condNow) (Get e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow)) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn e.basal_rate e.itm e.value condNow) (Get e.iPCA_Assertions e.BASAL_RATE
    condNow)) (Assert.DSLEq.eq (realOf (GetIn e.minimum_time_between_bolus e.itm e.value condNow))
    (realOf (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))))))))

/-- `prescription_okay/M`:  << I[[iPCA_Assertions::RxOKAY,now]] = true >> -/
def «prescription_okay/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem

/-- `vtbi/V`:  << realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) >> -/
def «vtbi/V» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (realOf (GetIn e.vtbi e.itm e.value condNow)) (realOf (Get e.iPCA_Assertions
    e.PRESCRIBED_VTBI condNow))

/-- `square_bolus_rate/V`:  << realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]) >> -/
def «square_bolus_rate/V» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (realOf (GetIn e.square_bolus_rate e.itm e.value condNow)) (realOf (Get
    e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow))

/-- `max_drug_per_hour/V`:  << realOf(I[[max_drug_per_hour::itm::value,now]]) = realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) >> -/
def «max_drug_per_hour/V» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (realOf (GetIn e.max_drug_per_hour e.itm e.value condNow)) (realOf (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow))

/-- `patient_bolus_rate/V`:  << realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) >> -/
def «patient_bolus_rate/V» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (realOf (GetIn e.patient_bolus_rate e.itm e.value condNow)) (realOf (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow))

/-- `basal_rate/V`:  << realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) >> -/
def «basal_rate/V» (e : Env) : Condition := fun condNow =>
    Assert.DSLEq.eq (realOf (GetIn e.basal_rate e.itm e.value condNow)) (realOf (Get
    e.iPCA_Assertions e.BASAL_RATE condNow))

/-- `badsoft/P`:  << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV() and AXIOM_Rx_IS_INTENDED_PRESCRIPTION()) and (not (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >= realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])) and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <= r ... >> -/
def «badsoft/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.drug_name condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow))
    (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.concentration condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (Get e.iPCA_Assertions e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.code condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.Prescription_Checker e.myRx e.drug_name condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.concentration condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_lower_hard
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.drug_name condNow)
    (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.concentration condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_RATE condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.Prescription_Checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.Prescription_Checker e.myRx
    e.minimum_time_between_bolus_feature condNow)))))))))) (Assert.DSLNot.neg (Assert.DSLAnd.conj
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_soft condNow)))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.basal_rate_upper_soft condNow)))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow)))))

/-- `soft_limit_warning/M`:  << SOFT_LIMIT_VIOLATED() >> -/
def «soft_limit_warning/M» (e : Env) : Condition := fun condNow =>
    Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow)))))))

/-- `yessoft.1/Q`:  << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >> -/
def «yessoft.1/Q» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow)))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.code condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.Prescription_Checker e.myRx e.drug_name condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.concentration condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.drug_name condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow))
    (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.concentration condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.drug_name condNow)
    (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.concentration condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_RATE condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.Prescription_Checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.Prescription_Checker e.myRx
    e.minimum_time_between_bolus_feature condNow))))))) (interpAt (Assert.DSLCond.toCond
    e.confirm_soft_limit_exception) condNow)))))

/-- `yessoft.2.8/P`:  << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and (not HARD_LIMIT_VIOLATED()) and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now and (I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) and (I[[square_bolus_rate::itm::value,now]] = I[[iPCA_Ass ... >> -/
def «yessoft.2.8/P» (e : Env) : Condition := fun condNow =>
    Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow)))))))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.code condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq
    (GetIn e.Prescription_Checker e.myRx e.drug_name condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.concentration condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.concentration
    condNow)))) (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem → Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.code condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.drug_name condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow))
    (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.concentration condNow) (GetIn
    e.Prescription_Checker e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj
    (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_hard condNow))))))))) (Assert.DSLOr.disj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT condNow) trueItem) (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_soft condNow))))))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx
    e.code condNow) (GetIn e.Prescription_Checker e.myDrugRecord e.code condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.Prescription_Checker e.myRx e.drug_name condNow)
    (GetIn e.Prescription_Checker e.myDrugRecord e.name condNow)) (Assert.DSLEq.eq (GetIn
    e.Prescription_Checker e.myRx e.concentration condNow) (GetIn e.Prescription_Checker
    e.myDrugRecord e.concentration condNow)))) (Assert.DSLAnd.conj (Assert.DSLNot.neg
    (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.vtbi_upper_hard condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf
    (GetIn e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLOr.disj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.CLINICIAN_APPROVED_SOFT_LIMIT
    condNow) trueItem) (Assert.DSLNot.neg (Assert.DSLNot.neg (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_lower_soft condNow)) (realOf (GetIn
    e.Prescription_Checker e.myRx e.vtbi_feature condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le
    (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.vtbi_upper_soft condNow))) (Assert.DSLAnd.conj
    (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.basal_rate_lower_soft
    condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate condNow)))
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.basal_rate_upper_soft condNow))) (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.patient_bolus_rate_upper_soft condNow))))))))))) → Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.RxOKAY condNow) trueItem)) (Assert.DSLAnd.conj (Assert.DSLNot.neg (Assert.DSLNot.neg
    (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myDrugRecord
    e.vtbi_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx e.vtbi_feature
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker e.myRx
    e.vtbi_feature condNow)) (realOf (GetIn e.Prescription_Checker e.myDrugRecord e.vtbi_upper_hard
    condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.basal_rate_lower_hard condNow)) (realOf (GetIn e.Prescription_Checker e.myRx
    e.basal_flow_rate condNow))) (Assert.DSLAnd.conj (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.basal_flow_rate condNow)) (realOf (GetIn e.Prescription_Checker
    e.myDrugRecord e.basal_rate_upper_hard condNow))) (Assert.DSLLe.le (realOf (GetIn
    e.Prescription_Checker e.myRx e.patient_bolus_rate_feature condNow)) (realOf (GetIn
    e.Prescription_Checker e.myDrugRecord e.patient_bolus_rate_upper_hard condNow)))))))))
    (Assert.DSLAnd.conj (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions
    e.SQUARE_BOLUS_RATE condNow) (GetIn e.Prescription_Checker e.myDrugRecord
    e.square_bolus_rate_typical condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow) (GetIn e.Prescription_Checker e.myRx
    e.patient_bolus_rate_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow) (GetIn e.Prescription_Checker e.myRx
    e.max_drug_per_hour_feature condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.BASAL_RATE condNow) (GetIn e.Prescription_Checker e.myRx e.basal_flow_rate
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (Get e.iPCA_Assertions e.PRESCRIBED_VTBI condNow)
    (GetIn e.Prescription_Checker e.myRx e.vtbi_feature condNow)) (Assert.DSLEq.eq (Get
    e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow) (GetIn e.Prescription_Checker e.myRx
    e.minimum_time_between_bolus_feature condNow))))))) (Assert.DSLAnd.conj (interpAt
    (Assert.DSLCond.toCond e.confirm_soft_limit_exception) condNow) (Assert.DSLAnd.conj
    (Assert.DSLEq.eq (GetIn e.vtbi e.itm e.value condNow) (Get e.iPCA_Assertions e.PRESCRIBED_VTBI
    condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.square_bolus_rate e.itm e.value condNow)
    (Get e.iPCA_Assertions e.SQUARE_BOLUS_RATE condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn
    e.max_drug_per_hour e.itm e.value condNow) (Get e.iPCA_Assertions e.MAX_DRUG_PER_HOUR condNow))
    (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn e.patient_bolus_rate e.itm e.value condNow) (Get
    e.iPCA_Assertions e.PATIENT_BOLUS_RATE condNow)) (Assert.DSLAnd.conj (Assert.DSLEq.eq (GetIn
    e.basal_rate e.itm e.value condNow) (Get e.iPCA_Assertions e.BASAL_RATE condNow))
    (Assert.DSLEq.eq (realOf (GetIn e.minimum_time_between_bolus e.itm e.value condNow)) (realOf
    (Get e.iPCA_Assertions e.MINIMUM_TIME_BETWEEN_BOLUS condNow)))))))))))))

/-! ## What each action of each transition's effect does, and its triple -/

/-- What a performance `a` of `getrx.1`:  `accept AadlEvent via check_prescription` does. -/
def «sem:getrx.1» (e : Env) (a : Occurrence) : Prop :=
  ((«getrx.1/Q» e) (birth a) → («getrx.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `getrx.2`:  `assign myRx := prescription.itm.value` does. -/
def «sem:getrx.2» (e : Env) (a : Occurrence) : Prop :=
  ((«getrx.2/W» e) (birth a) → («getrx.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `getrx.3`:  `assign get_drug_record.itm.value := myRx.code` does. -/
def «sem:getrx.3» (e : Env) (a : Occurrence) : Prop :=
  ((«getrx.3/W» e) (birth a) → («getrx.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `getrx.4`:  `send get_drug_record.itm via get_drug_record` does. -/
def «sem:getrx.4» (e : Env) (a : Occurrence) : Prop :=
  ((«getrx.3/Q» e) (birth a) → («getrx.3/Q» e) (effectiveEnd a)) ∧ Occurs e.get_drug_record (effectiveEnd a)

/-- What a performance `a` of `getrx`:  `first start; then accept AadlEvent via check_prescription { @Assert{k=AssertKind` does. -/
def «sem:getrx» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 a3 a4 : Occurrence,
    CarryStart («getrx.1/Q» e) a a1 ∧ Carry («getrx.1/Q» e) a1 a2 ∧ Carry («getrx.2/Q» e) a2 a3 ∧ Carry («getrx.3/Q» e) a3 a4 ∧ CarryDone (fun _ => True) a4 a ∧
    «sem:getrx.1» e a1 ∧ «sem:getrx.2» e a2 ∧ «sem:getrx.3» e a3 ∧ «sem:getrx.4» e a4

/-- What a performance `a` of `getdr`:  `first start; then accept AadlEvent via the_drug_record { @Assert{k=AssertKind::p` does. -/
def «sem:getdr» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `dnil.1`:  `accept AadlEvent via drug_not_in_library` does. -/
def «sem:dnil.1» (e : Env) (a : Occurrence) : Prop :=
  ((«dnil.1/Q» e) (birth a) → («dnil.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `dnil`:  `first start; then accept AadlEvent via drug_not_in_library { @Assert{k=AssertKin` does. -/
def «sem:dnil» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («dnil.1/Q» e) a a1 ∧ CarryDone («dnil.1/Q» e) a1 a ∧
    «sem:dnil.1» e a1

/-- What a performance `a` of `badhard.2`:  `send new AadlEvent() via hard_limit_violated` does. -/
def «sem:badhard.2» (e : Env) (a : Occurrence) : Prop :=
  ((«badhard.1/Q» e) (birth a) → («badhard.1/Q» e) (effectiveEnd a)) ∧ Occurs e.hard_limit_violated (effectiveEnd a)

/-- What a performance `a` of `badhard`:  `first start; then send new AadlEvent() via hard_limit_violated { @Assert{k=Asser` does. -/
def «sem:badhard» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («badhard.1/Q» e) a a1 ∧ CarryDone (M_BadRx e) a1 a ∧
    «sem:badhard.2» e a1

/-- What a performance `a` of `oksoft.1.1`:  `send new AadlEvent() via prescription_okay` does. -/
def «sem:oksoft.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft/P» e) (birth a) → («oksoft/P» e) (effectiveEnd a)) ∧ Occurs e.prescription_okay (effectiveEnd a)

/-- What a performance `a` of `oksoft.1`:  `first start; then send new AadlEvent() via prescription_okay; then done;` does. -/
def «sem:oksoft.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («oksoft/P» e) a a1 ∧ CarryDone (fun _ => True) a1 a ∧
    «sem:oksoft.1.1» e a1

/-- What a performance `a` of `oksoft.2.1`:  `assign vtbi.itm.value := myRx.vtbi` does. -/
def «sem:oksoft.2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.2.1/W» e) (birth a) → («oksoft.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `oksoft.2.2`:  `send vtbi.itm via vtbi` does. -/
def «sem:oksoft.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.2/Q» e) (birth a) → («oksoft.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `oksoft.2`:  `first start; then assign vtbi.itm.value := myRx.vtbi { @Assert{k=AssertKind::pos` does. -/
def «sem:oksoft.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («oksoft/P» e) a a1 ∧ Carry («oksoft.2/Q» e) a1 a2 ∧ CarryDone («oksoft.2/Q» e) a2 a ∧
    «sem:oksoft.2.1» e a1 ∧ «sem:oksoft.2.2» e a2

/-- What a performance `a` of `oksoft.3.1`:  `assign square_bolus_rate.itm.value := myDrugRecord.square_bolus_rate_typical` does. -/
def «sem:oksoft.3.1» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.3.1/W» e) (birth a) → («oksoft.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `oksoft.3.2`:  `send square_bolus_rate.itm via square_bolus_rate` does. -/
def «sem:oksoft.3.2» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.3/Q» e) (birth a) → («oksoft.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `oksoft.3`:  `first start; then assign square_bolus_rate.itm.value := myDrugRecord.square_bolu` does. -/
def «sem:oksoft.3» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («oksoft/P» e) a a1 ∧ Carry («oksoft.3/Q» e) a1 a2 ∧ CarryDone («oksoft.3/Q» e) a2 a ∧
    «sem:oksoft.3.1» e a1 ∧ «sem:oksoft.3.2» e a2

/-- What a performance `a` of `oksoft.4.1`:  `assign max_drug_per_hour.itm.value := myRx.max_drug_per_hour` does. -/
def «sem:oksoft.4.1» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.4.1/W» e) (birth a) → («oksoft.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `oksoft.4.2`:  `send max_drug_per_hour.itm via max_drug_per_hour` does. -/
def «sem:oksoft.4.2» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.4/Q» e) (birth a) → («oksoft.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `oksoft.4`:  `first start; then assign max_drug_per_hour.itm.value := myRx.max_drug_per_hour {` does. -/
def «sem:oksoft.4» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («oksoft/P» e) a a1 ∧ Carry («oksoft.4/Q» e) a1 a2 ∧ CarryDone («oksoft.4/Q» e) a2 a ∧
    «sem:oksoft.4.1» e a1 ∧ «sem:oksoft.4.2» e a2

/-- What a performance `a` of `oksoft.5.1`:  `assign patient_bolus_rate.itm.value := myRx.patient_bolus_rate` does. -/
def «sem:oksoft.5.1» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.5.1/W» e) (birth a) → («oksoft.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `oksoft.5.2`:  `send patient_bolus_rate.itm via patient_bolus_rate` does. -/
def «sem:oksoft.5.2» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.5/Q» e) (birth a) → («oksoft.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `oksoft.5`:  `first start; then assign patient_bolus_rate.itm.value := myRx.patient_bolus_rate` does. -/
def «sem:oksoft.5» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («oksoft/P» e) a a1 ∧ Carry («oksoft.5/Q» e) a1 a2 ∧ CarryDone («oksoft.5/Q» e) a2 a ∧
    «sem:oksoft.5.1» e a1 ∧ «sem:oksoft.5.2» e a2

/-- What a performance `a` of `oksoft.6.1`:  `assign basal_rate.itm.value := myRx.basal_flow_rate` does. -/
def «sem:oksoft.6.1» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.6.1/W» e) (birth a) → («oksoft.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `oksoft.6.2`:  `send basal_rate.itm via basal_rate` does. -/
def «sem:oksoft.6.2» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.6/Q» e) (birth a) → («oksoft.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `oksoft.6`:  `first start; then assign basal_rate.itm.value := myRx.basal_flow_rate { @Assert{` does. -/
def «sem:oksoft.6» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («oksoft/P» e) a a1 ∧ Carry («oksoft.6/Q» e) a1 a2 ∧ CarryDone («oksoft.6/Q» e) a2 a ∧
    «sem:oksoft.6.1» e a1 ∧ «sem:oksoft.6.2» e a2

/-- What a performance `a` of `oksoft.7.1`:  `assign minimum_time_between_bolus.itm.value := myRx.minimum_time_between_bolus` does. -/
def «sem:oksoft.7.1» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.7.1/W» e) (birth a) → («oksoft.7/Q» e) (effectiveEnd a))

/-- What a performance `a` of `oksoft.7.2`:  `send minimum_time_between_bolus.itm via minimum_time_between_bolus` does. -/
def «sem:oksoft.7.2» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.7/Q» e) (birth a) → («oksoft.7/Q» e) (effectiveEnd a))

/-- What a performance `a` of `oksoft.7`:  `first start; then assign minimum_time_between_bolus.itm.value := myRx.minimum_ti` does. -/
def «sem:oksoft.7» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («oksoft/P» e) a a1 ∧ Carry («oksoft.7/Q» e) a1 a2 ∧ CarryDone («oksoft.7/Q» e) a2 a ∧
    «sem:oksoft.7.1» e a1 ∧ «sem:oksoft.7.2» e a2

/-- What a performance `a` of `oksoft`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:oksoft» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 b3 b4 b5 b6 b7 : Occurrence,
    CarryBranch («oksoft/P» e) a b1 ∧ CarryFrame (fun _ => True) b1 a ∧ CarryBranch («oksoft/P» e) a b2 ∧ CarryFrame («oksoft.2/Q» e) b2 a ∧ CarryBranch («oksoft/P» e) a b3 ∧ CarryFrame («oksoft.3/Q» e) b3 a ∧ CarryBranch («oksoft/P» e) a b4 ∧ CarryFrame («oksoft.4/Q» e) b4 a ∧ CarryBranch («oksoft/P» e) a b5 ∧ CarryFrame («oksoft.5/Q» e) b5 a ∧ CarryBranch («oksoft/P» e) a b6 ∧ CarryFrame («oksoft.6/Q» e) b6 a ∧ CarryBranch («oksoft/P» e) a b7 ∧ CarryFrame («oksoft.7/Q» e) b7 a ∧ CarryThrough («oksoft/F» e) a
    ∧ «sem:oksoft.1» e b1 ∧ «sem:oksoft.2» e b2 ∧ «sem:oksoft.3» e b3 ∧ «sem:oksoft.4» e b4 ∧ «sem:oksoft.5» e b5 ∧ «sem:oksoft.6» e b6 ∧ «sem:oksoft.7» e b7

/-- What a performance `a` of `badsoft.2`:  `send new AadlEvent() via soft_limit_warning` does. -/
def «sem:badsoft.2» (e : Env) (a : Occurrence) : Prop :=
  ((M_SoftLimit e) (birth a) → (M_SoftLimit e) (effectiveEnd a)) ∧ Occurs e.soft_limit_warning (effectiveEnd a)

/-- What a performance `a` of `badsoft`:  `first start; then send new AadlEvent() via soft_limit_warning { @Assert{k=Assert` does. -/
def «sem:badsoft» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart (M_SoftLimit e) a a1 ∧ CarryDone (M_SoftLimit e) a1 a ∧
    «sem:badsoft.2» e a1

/-- What a performance `a` of `yessoft.1`:  `accept AadlEvent via confirm_soft_limit_exception` does. -/
def «sem:yessoft.1» (e : Env) (a : Occurrence) : Prop :=
  ((«yessoft.1/Q» e) (birth a) → («yessoft.1/Q» e) (effectiveEnd a))

/-- What a performance `a` of `yessoft.2.1.1`:  `send new AadlEvent() via prescription_okay` does. -/
def «sem:yessoft.2.1.1» (e : Env) (a : Occurrence) : Prop :=
  ((«yessoft.1/Q» e) (birth a) → («yessoft.1/Q» e) (effectiveEnd a)) ∧ Occurs e.prescription_okay (effectiveEnd a)

/-- What a performance `a` of `yessoft.2.1`:  `first start; then send new AadlEvent() via prescription_okay; then done;` does. -/
def «sem:yessoft.2.1» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 : Occurrence,
    CarryStart («yessoft.1/Q» e) a a1 ∧ CarryDone (fun _ => True) a1 a ∧
    «sem:yessoft.2.1.1» e a1

/-- What a performance `a` of `yessoft.2.2.1`:  `assign vtbi.itm.value := myRx.vtbi` does. -/
def «sem:yessoft.2.2.1» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.2.1/W» e) (birth a) → («oksoft.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `yessoft.2.2.2`:  `send vtbi.itm via vtbi` does. -/
def «sem:yessoft.2.2.2» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.2/Q» e) (birth a) → («oksoft.2/Q» e) (effectiveEnd a))

/-- What a performance `a` of `yessoft.2.2`:  `first start; then assign vtbi.itm.value := myRx.vtbi { @Assert{k=AssertKind::pos` does. -/
def «sem:yessoft.2.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («yessoft.1/Q» e) a a1 ∧ Carry («oksoft.2/Q» e) a1 a2 ∧ CarryDone («oksoft.2/Q» e) a2 a ∧
    «sem:yessoft.2.2.1» e a1 ∧ «sem:yessoft.2.2.2» e a2

/-- What a performance `a` of `yessoft.2.3.1`:  `assign square_bolus_rate.itm.value := myDrugRecord.square_bolus_rate_typical` does. -/
def «sem:yessoft.2.3.1» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.3.1/W» e) (birth a) → («oksoft.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `yessoft.2.3.2`:  `send square_bolus_rate.itm via square_bolus_rate` does. -/
def «sem:yessoft.2.3.2» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.3/Q» e) (birth a) → («oksoft.3/Q» e) (effectiveEnd a))

/-- What a performance `a` of `yessoft.2.3`:  `first start; then assign square_bolus_rate.itm.value := myDrugRecord.square_bolu` does. -/
def «sem:yessoft.2.3» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («yessoft.1/Q» e) a a1 ∧ Carry («oksoft.3/Q» e) a1 a2 ∧ CarryDone («oksoft.3/Q» e) a2 a ∧
    «sem:yessoft.2.3.1» e a1 ∧ «sem:yessoft.2.3.2» e a2

/-- What a performance `a` of `yessoft.2.4.1`:  `assign max_drug_per_hour.itm.value := myRx.max_drug_per_hour` does. -/
def «sem:yessoft.2.4.1» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.4.1/W» e) (birth a) → («oksoft.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `yessoft.2.4.2`:  `send max_drug_per_hour.itm via max_drug_per_hour` does. -/
def «sem:yessoft.2.4.2» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.4/Q» e) (birth a) → («oksoft.4/Q» e) (effectiveEnd a))

/-- What a performance `a` of `yessoft.2.4`:  `first start; then assign max_drug_per_hour.itm.value := myRx.max_drug_per_hour {` does. -/
def «sem:yessoft.2.4» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («yessoft.1/Q» e) a a1 ∧ Carry («oksoft.4/Q» e) a1 a2 ∧ CarryDone («oksoft.4/Q» e) a2 a ∧
    «sem:yessoft.2.4.1» e a1 ∧ «sem:yessoft.2.4.2» e a2

/-- What a performance `a` of `yessoft.2.5.1`:  `assign patient_bolus_rate.itm.value := myRx.patient_bolus_rate` does. -/
def «sem:yessoft.2.5.1» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.5.1/W» e) (birth a) → («oksoft.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `yessoft.2.5.2`:  `send patient_bolus_rate.itm via patient_bolus_rate` does. -/
def «sem:yessoft.2.5.2» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.5/Q» e) (birth a) → («oksoft.5/Q» e) (effectiveEnd a))

/-- What a performance `a` of `yessoft.2.5`:  `first start; then assign patient_bolus_rate.itm.value := myRx.patient_bolus_rate` does. -/
def «sem:yessoft.2.5» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («yessoft.1/Q» e) a a1 ∧ Carry («oksoft.5/Q» e) a1 a2 ∧ CarryDone («oksoft.5/Q» e) a2 a ∧
    «sem:yessoft.2.5.1» e a1 ∧ «sem:yessoft.2.5.2» e a2

/-- What a performance `a` of `yessoft.2.6.1`:  `assign basal_rate.itm.value := myRx.basal_flow_rate` does. -/
def «sem:yessoft.2.6.1» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.6.1/W» e) (birth a) → («oksoft.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `yessoft.2.6.2`:  `send basal_rate.itm via basal_rate` does. -/
def «sem:yessoft.2.6.2» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.6/Q» e) (birth a) → («oksoft.6/Q» e) (effectiveEnd a))

/-- What a performance `a` of `yessoft.2.6`:  `first start; then assign basal_rate.itm.value := myRx.basal_flow_rate { @Assert{` does. -/
def «sem:yessoft.2.6» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («yessoft.1/Q» e) a a1 ∧ Carry («oksoft.6/Q» e) a1 a2 ∧ CarryDone («oksoft.6/Q» e) a2 a ∧
    «sem:yessoft.2.6.1» e a1 ∧ «sem:yessoft.2.6.2» e a2

/-- What a performance `a` of `yessoft.2.7.1`:  `assign minimum_time_between_bolus.itm.value := myRx.minimum_time_between_bolus` does. -/
def «sem:yessoft.2.7.1» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.7.1/W» e) (birth a) → («oksoft.7/Q» e) (effectiveEnd a))

/-- What a performance `a` of `yessoft.2.7.2`:  `send minimum_time_between_bolus.itm via minimum_time_between_bolus` does. -/
def «sem:yessoft.2.7.2» (e : Env) (a : Occurrence) : Prop :=
  ((«oksoft.7/Q» e) (birth a) → («oksoft.7/Q» e) (effectiveEnd a))

/-- What a performance `a` of `yessoft.2.7`:  `first start; then assign minimum_time_between_bolus.itm.value := myRx.minimum_ti` does. -/
def «sem:yessoft.2.7» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («yessoft.1/Q» e) a a1 ∧ Carry («oksoft.7/Q» e) a1 a2 ∧ CarryDone («oksoft.7/Q» e) a2 a ∧
    «sem:yessoft.2.7.1» e a1 ∧ «sem:yessoft.2.7.2» e a2

/-- What a performance `a` of `yessoft.2`:  `action outputs { first start; then fork concurrently; then okay; then vtbi_out; ` does. -/
def «sem:yessoft.2» (e : Env) (a : Occurrence) : Prop :=
  ∃ b1 b2 b3 b4 b5 b6 b7 : Occurrence,
    CarryBranch («yessoft.1/Q» e) a b1 ∧ CarryFrame (fun _ => True) b1 a ∧ CarryBranch («yessoft.1/Q» e) a b2 ∧ CarryFrame («oksoft.2/Q» e) b2 a ∧ CarryBranch («yessoft.1/Q» e) a b3 ∧ CarryFrame («oksoft.3/Q» e) b3 a ∧ CarryBranch («yessoft.1/Q» e) a b4 ∧ CarryFrame («oksoft.4/Q» e) b4 a ∧ CarryBranch («yessoft.1/Q» e) a b5 ∧ CarryFrame («oksoft.5/Q» e) b5 a ∧ CarryBranch («yessoft.1/Q» e) a b6 ∧ CarryFrame («oksoft.6/Q» e) b6 a ∧ CarryBranch («yessoft.1/Q» e) a b7 ∧ CarryFrame («oksoft.7/Q» e) b7 a ∧ CarryThrough («yessoft.2/F» e) a
    ∧ «sem:yessoft.2.1» e b1 ∧ «sem:yessoft.2.2» e b2 ∧ «sem:yessoft.2.3» e b3 ∧ «sem:yessoft.2.4» e b4 ∧ «sem:yessoft.2.5» e b5 ∧ «sem:yessoft.2.6» e b6 ∧ «sem:yessoft.2.7» e b7

/-- What a performance `a` of `yessoft`:  `// BLESS's concurrent composition (&): a fork of disjoint branches first start; ` does. -/
def «sem:yessoft» (e : Env) (a : Occurrence) : Prop :=
  ∃ a1 a2 : Occurrence,
    CarryStart («yessoft.1/Q» e) a a1 ∧ Carry («yessoft.1/Q» e) a1 a2 ∧ CarryDone (M_OutputRx e) a2 a ∧
    «sem:yessoft.1» e a1 ∧ «sem:yessoft.2» e a2

/-- What a performance `a` of `nosoft`:  `first start; then accept AadlEvent via reject_soft_limit_exception { @Assert{k=A` does. -/
def «sem:nosoft» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `inactive`:  `first start; then accept AadlEvent via long_pause; then done;` does. -/
def «sem:inactive» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `late_confirm`:  `first start; then accept AadlEvent via confirm_soft_limit_exception; then done;` does. -/
def «sem:late_confirm» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `late_reject`:  `first start; then accept AadlEvent via reject_soft_limit_exception; then done;` does. -/
def «sem:late_reject» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `quit_WaitForRx`:  `first start; then accept AadlEvent via quit { @Assert{k=AssertKind::post; f="<< ` does. -/
def «sem:quit_WaitForRx» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `quit_GettingDrugRecord`:  `first start; then accept AadlEvent via quit { @Assert{k=AssertKind::post; f="<< ` does. -/
def «sem:quit_GettingDrugRecord» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `quit_OutputRx`:  `first start; then accept AadlEvent via quit { @Assert{k=AssertKind::post; f="<< ` does. -/
def «sem:quit_OutputRx» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `quit_SoftLimit`:  `first start; then accept AadlEvent via quit { @Assert{k=AssertKind::post; f="<< ` does. -/
def «sem:quit_SoftLimit» (e : Env) (a : Occurrence) : Prop :=
  True

/-- What a performance `a` of `quit_BadRx`:  `first start; then accept AadlEvent via quit { @Assert{k=AssertKind::post; f="<< ` does. -/
def «sem:quit_BadRx» (e : Env) (a : Occurrence) : Prop :=
  True

open PC_2.Prescription_Checker.i in
section
theorem «tri:getrx.1» (e : Env) (a : Occurrence) (h : «sem:getrx.1» e a) :
    Triple («getrx.1/Q» e) a («getrx.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:getrx.2» (e : Env) (a : Occurrence) (h : «sem:getrx.2» e a) :
    Triple («getrx.1/Q» e) a («getrx.2/Q» e) :=
  reduce_assignment h (fun t h => («getrx.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:getrx.3» (e : Env) (a : Occurrence) (h : «sem:getrx.3» e a) :
    Triple («getrx.2/Q» e) a («getrx.3/Q» e) :=
  reduce_assignment h (fun t h => («getrx.3.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:getrx.4» (e : Env) (a : Occurrence) (h : «sem:getrx.4» e a) :
    Triple («getrx.3/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:getrx» (e : Env) (a : Occurrence) (h : «sem:getrx» e a) :
    Triple («getrx.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:getdr» (e : Env) (a : Occurrence) (h : «sem:getdr» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:dnil.1» (e : Env) (a : Occurrence) (h : «sem:dnil.1» e a) :
    Triple («dnil.1/Q» e) a («dnil.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:dnil» (e : Env) (a : Occurrence) (h : «sem:dnil» e a) :
    Triple («dnil.1/Q» e) a (M_BadRx e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_one («tri:dnil.1» e a1 hs1))
       hd (fun t h => («dnil.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:badhard.2» (e : Env) (a : Occurrence) (h : «sem:badhard.2» e a) :
    Triple («badhard.1/Q» e) a (M_BadRx e) :=
  (reduce_send_event_port (M := («badhard.1/Q» e)) h.1 h.2 (fun _ h => h)
    (fun t h => («badhard.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:badhard» (e : Env) (a : Occurrence) (h : «sem:badhard» e a) :
    Triple («badhard/P» e) a (M_BadRx e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun t h => («badhard.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)) hst
       (span_one («tri:badhard.2» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:oksoft.1.1» (e : Env) (a : Occurrence) (h : «sem:oksoft.1.1» e a) :
    Triple («oksoft/P» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:oksoft.1» (e : Env) (a : Occurrence) (h : «sem:oksoft.1» e a) :
    Triple («oksoft/P» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:oksoft.2.1» (e : Env) (a : Occurrence) (h : «sem:oksoft.2.1» e a) :
    Triple («oksoft/P» e) a («oksoft.2/Q» e) :=
  reduce_assignment h (fun t h => («oksoft.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:oksoft.2.2» (e : Env) (a : Occurrence) (h : «sem:oksoft.2.2» e a) :
    Triple («oksoft.2/Q» e) a («oksoft.2/Q» e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun _ h => h)).1

theorem «tri:oksoft.2» (e : Env) (a : Occurrence) (h : «sem:oksoft.2» e a) :
    Triple («oksoft/P» e) a («oksoft.2/Q» e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:oksoft.2.1» e a1 hs1)) hc1 («tri:oksoft.2.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:oksoft.3.1» (e : Env) (a : Occurrence) (h : «sem:oksoft.3.1» e a) :
    Triple («oksoft/P» e) a («oksoft.3/Q» e) :=
  reduce_assignment h (fun t h => («oksoft.3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:oksoft.3.2» (e : Env) (a : Occurrence) (h : «sem:oksoft.3.2» e a) :
    Triple («oksoft.3/Q» e) a («oksoft.3/Q» e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun _ h => h)).1

theorem «tri:oksoft.3» (e : Env) (a : Occurrence) (h : «sem:oksoft.3» e a) :
    Triple («oksoft/P» e) a («oksoft.3/Q» e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:oksoft.3.1» e a1 hs1)) hc1 («tri:oksoft.3.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:oksoft.4.1» (e : Env) (a : Occurrence) (h : «sem:oksoft.4.1» e a) :
    Triple («oksoft/P» e) a («oksoft.4/Q» e) :=
  reduce_assignment h (fun t h => («oksoft.4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:oksoft.4.2» (e : Env) (a : Occurrence) (h : «sem:oksoft.4.2» e a) :
    Triple («oksoft.4/Q» e) a («oksoft.4/Q» e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun _ h => h)).1

theorem «tri:oksoft.4» (e : Env) (a : Occurrence) (h : «sem:oksoft.4» e a) :
    Triple («oksoft/P» e) a («oksoft.4/Q» e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:oksoft.4.1» e a1 hs1)) hc1 («tri:oksoft.4.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:oksoft.5.1» (e : Env) (a : Occurrence) (h : «sem:oksoft.5.1» e a) :
    Triple («oksoft/P» e) a («oksoft.5/Q» e) :=
  reduce_assignment h (fun t h => («oksoft.5.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:oksoft.5.2» (e : Env) (a : Occurrence) (h : «sem:oksoft.5.2» e a) :
    Triple («oksoft.5/Q» e) a («oksoft.5/Q» e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun _ h => h)).1

theorem «tri:oksoft.5» (e : Env) (a : Occurrence) (h : «sem:oksoft.5» e a) :
    Triple («oksoft/P» e) a («oksoft.5/Q» e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:oksoft.5.1» e a1 hs1)) hc1 («tri:oksoft.5.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:oksoft.6.1» (e : Env) (a : Occurrence) (h : «sem:oksoft.6.1» e a) :
    Triple («oksoft/P» e) a («oksoft.6/Q» e) :=
  reduce_assignment h (fun t h => («oksoft.6.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:oksoft.6.2» (e : Env) (a : Occurrence) (h : «sem:oksoft.6.2» e a) :
    Triple («oksoft.6/Q» e) a («oksoft.6/Q» e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun _ h => h)).1

theorem «tri:oksoft.6» (e : Env) (a : Occurrence) (h : «sem:oksoft.6» e a) :
    Triple («oksoft/P» e) a («oksoft.6/Q» e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:oksoft.6.1» e a1 hs1)) hc1 («tri:oksoft.6.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:oksoft.7.1» (e : Env) (a : Occurrence) (h : «sem:oksoft.7.1» e a) :
    Triple («oksoft/P» e) a («oksoft.7/Q» e) :=
  reduce_assignment h (fun t h => («oksoft.7.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:oksoft.7.2» (e : Env) (a : Occurrence) (h : «sem:oksoft.7.2» e a) :
    Triple («oksoft.7/Q» e) a («oksoft.7/Q» e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun _ h => h)).1

theorem «tri:oksoft.7» (e : Env) (a : Occurrence) (h : «sem:oksoft.7» e a) :
    Triple («oksoft/P» e) a («oksoft.7/Q» e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:oksoft.7.1» e a1 hs1)) hc1 («tri:oksoft.7.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:oksoft» (e : Env) (a : Occurrence) (h : «sem:oksoft» e a) :
    Triple («oksoft/P» e) a (M_OutputRx e) :=
  by obtain ⟨b1, b2, b3, b4, b5, b6, b7, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hcb5, hcf5, hcb6, hcf6, hcb7, hcf7, hft, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     intro hP
     have q1 := hcf1 («tri:oksoft.1» e b1 hs1 (hcb1 hP))
     have q2 := hcf2 («tri:oksoft.2» e b2 hs2 (hcb2 hP))
     have q3 := hcf3 («tri:oksoft.3» e b3 hs3 (hcb3 hP))
     have q4 := hcf4 («tri:oksoft.4» e b4 hs4 (hcb4 hP))
     have q5 := hcf5 («tri:oksoft.5» e b5 hs5 (hcb5 hP))
     have q6 := hcf6 («tri:oksoft.6» e b6 hs6 (hcb6 hP))
     have q7 := hcf7 («tri:oksoft.7» e b7 hs7 (hcb7 hP))
     have hf : («oksoft/F» e) (birth a) := by
       (dsimp only [M_BadRx, M_HardLimitsMet, M_OutputRx, M_RxValid, M_SoftLimit, «CheckRx/serban», «HardLimitsMet/serban», «RxValid/serban», «badhard.1/Q», «badhard/P», «dnil.1/Q», «getrx.1/Q», «getrx.2/Q», «getrx.2/W», «getrx.3/Q», «getrx.3/W», «oksoft.2.1/W», «oksoft.2/Q», «oksoft.3.1/W», «oksoft.3/Q», «oksoft.4.1/W», «oksoft.4/Q», «oksoft.5.1/W», «oksoft.5/Q», «oksoft.6.1/W», «oksoft.6/Q», «oksoft.7.1/W», «oksoft.7/Q», «oksoft.8/P», «oksoft/F», «oksoft/P», «yessoft.2/F»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     have hj : («oksoft.8/P» e) (effectiveEnd a) := by
       have hF := hft hf
       (dsimp only [M_BadRx, M_HardLimitsMet, M_OutputRx, M_RxValid, M_SoftLimit, «CheckRx/serban», «HardLimitsMet/serban», «RxValid/serban», «badhard.1/Q», «badhard/P», «dnil.1/Q», «getrx.1/Q», «getrx.2/Q», «getrx.2/W», «getrx.3/Q», «getrx.3/W», «oksoft.2.1/W», «oksoft.2/Q», «oksoft.3.1/W», «oksoft.3/Q», «oksoft.4.1/W», «oksoft.4/Q», «oksoft.5.1/W», «oksoft.5/Q», «oksoft.6.1/W», «oksoft.6/Q», «oksoft.7.1/W», «oksoft.7/Q», «oksoft.8/P», «oksoft/F», «oksoft/P», «yessoft.2/F»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     exact («oksoft.8» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hj)

theorem «tri:badsoft.2» (e : Env) (a : Occurrence) (h : «sem:badsoft.2» e a) :
    Triple (M_SoftLimit e) a (M_SoftLimit e) :=
  (reduce_send_event_port (M := (M_SoftLimit e)) h.1 h.2 (fun _ h => h)
    (fun t h => («badsoft.2.2» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))).1

theorem «tri:badsoft» (e : Env) (a : Occurrence) (h : «sem:badsoft» e a) :
    Triple («badsoft/P» e) a (M_SoftLimit e) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     exact reduce_succession (fun t h => («badsoft.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)) hst
       (span_one («tri:badsoft.2» e a1 hs1))
       hd (fun _ h => h)

theorem «tri:yessoft.1» (e : Env) (a : Occurrence) (h : «sem:yessoft.1» e a) :
    Triple («yessoft.1/Q» e) a («yessoft.1/Q» e) :=
  reduce_accept h (fun _ h => h)

theorem «tri:yessoft.2.1.1» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.1.1» e a) :
    Triple («yessoft.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:yessoft.2.1» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.1» e a) :
    Triple («yessoft.1/Q» e) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:yessoft.2.2.1» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.2.1» e a) :
    Triple («yessoft.1/Q» e) a («oksoft.2/Q» e) :=
  reduce_assignment h (fun t h => («yessoft.2.2.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:yessoft.2.2.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.2.2» e a) :
    Triple («oksoft.2/Q» e) a («oksoft.2/Q» e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun _ h => h)).1

theorem «tri:yessoft.2.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.2» e a) :
    Triple («yessoft.1/Q» e) a («oksoft.2/Q» e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:yessoft.2.2.1» e a1 hs1)) hc1 («tri:yessoft.2.2.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:yessoft.2.3.1» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.3.1» e a) :
    Triple («yessoft.1/Q» e) a («oksoft.3/Q» e) :=
  reduce_assignment h (fun t h => («yessoft.2.3.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:yessoft.2.3.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.3.2» e a) :
    Triple («oksoft.3/Q» e) a («oksoft.3/Q» e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun _ h => h)).1

theorem «tri:yessoft.2.3» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.3» e a) :
    Triple («yessoft.1/Q» e) a («oksoft.3/Q» e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:yessoft.2.3.1» e a1 hs1)) hc1 («tri:yessoft.2.3.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:yessoft.2.4.1» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.4.1» e a) :
    Triple («yessoft.1/Q» e) a («oksoft.4/Q» e) :=
  reduce_assignment h (fun t h => («yessoft.2.4.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:yessoft.2.4.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.4.2» e a) :
    Triple («oksoft.4/Q» e) a («oksoft.4/Q» e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun _ h => h)).1

theorem «tri:yessoft.2.4» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.4» e a) :
    Triple («yessoft.1/Q» e) a («oksoft.4/Q» e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:yessoft.2.4.1» e a1 hs1)) hc1 («tri:yessoft.2.4.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:yessoft.2.5.1» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.5.1» e a) :
    Triple («yessoft.1/Q» e) a («oksoft.5/Q» e) :=
  reduce_assignment h (fun t h => («yessoft.2.5.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:yessoft.2.5.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.5.2» e a) :
    Triple («oksoft.5/Q» e) a («oksoft.5/Q» e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun _ h => h)).1

theorem «tri:yessoft.2.5» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.5» e a) :
    Triple («yessoft.1/Q» e) a («oksoft.5/Q» e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:yessoft.2.5.1» e a1 hs1)) hc1 («tri:yessoft.2.5.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:yessoft.2.6.1» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.6.1» e a) :
    Triple («yessoft.1/Q» e) a («oksoft.6/Q» e) :=
  reduce_assignment h (fun t h => («yessoft.2.6.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:yessoft.2.6.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.6.2» e a) :
    Triple («oksoft.6/Q» e) a («oksoft.6/Q» e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun _ h => h)).1

theorem «tri:yessoft.2.6» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.6» e a) :
    Triple («yessoft.1/Q» e) a («oksoft.6/Q» e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:yessoft.2.6.1» e a1 hs1)) hc1 («tri:yessoft.2.6.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:yessoft.2.7.1» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.7.1» e a) :
    Triple («yessoft.1/Q» e) a («oksoft.7/Q» e) :=
  reduce_assignment h (fun t h => («yessoft.2.7.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))

theorem «tri:yessoft.2.7.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.7.2» e a) :
    Triple («oksoft.7/Q» e) a («oksoft.7/Q» e) :=
  (reduce_send_data_port (V := fun _ => True) h (fun _ _ => trivial) (fun _ h => h)).1

theorem «tri:yessoft.2.7» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.7» e a) :
    Triple («yessoft.1/Q» e) a («oksoft.7/Q» e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:yessoft.2.7.1» e a1 hs1)) hc1 («tri:yessoft.2.7.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:yessoft.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2» e a) :
    Triple («yessoft.1/Q» e) a (M_OutputRx e) :=
  by obtain ⟨b1, b2, b3, b4, b5, b6, b7, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hcb5, hcf5, hcb6, hcf6, hcb7, hcf7, hft, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     intro hP
     have q1 := hcf1 («tri:yessoft.2.1» e b1 hs1 (hcb1 hP))
     have q2 := hcf2 («tri:yessoft.2.2» e b2 hs2 (hcb2 hP))
     have q3 := hcf3 («tri:yessoft.2.3» e b3 hs3 (hcb3 hP))
     have q4 := hcf4 («tri:yessoft.2.4» e b4 hs4 (hcb4 hP))
     have q5 := hcf5 («tri:yessoft.2.5» e b5 hs5 (hcb5 hP))
     have q6 := hcf6 («tri:yessoft.2.6» e b6 hs6 (hcb6 hP))
     have q7 := hcf7 («tri:yessoft.2.7» e b7 hs7 (hcb7 hP))
     have hf : («yessoft.2/F» e) (birth a) := by
       (dsimp only [M_BadRx, M_HardLimitsMet, M_OutputRx, M_RxValid, M_SoftLimit, «CheckRx/serban», «HardLimitsMet/serban», «RxValid/serban», «badhard.1/Q», «badhard/P», «badsoft/P», «basal_rate/V», «dnil.1/Q», «getrx.1/Q», «getrx.2/Q», «getrx.2/W», «getrx.3/Q», «getrx.3/W», «max_drug_per_hour/V», «oksoft.2.1/W», «oksoft.2/Q», «oksoft.3.1/W», «oksoft.3/Q», «oksoft.4.1/W», «oksoft.4/Q», «oksoft.5.1/W», «oksoft.5/Q», «oksoft.6.1/W», «oksoft.6/Q», «oksoft.7.1/W», «oksoft.7/Q», «oksoft.8/P», «oksoft/F», «oksoft/P», «patient_bolus_rate/V», «prescription_okay/M», «soft_limit_warning/M», «square_bolus_rate/V», «vtbi/V», «yessoft.1/Q», «yessoft.2.8/P», «yessoft.2/F»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     have hj : («yessoft.2.8/P» e) (effectiveEnd a) := by
       have hF := hft hf
       (dsimp only [M_BadRx, M_HardLimitsMet, M_OutputRx, M_RxValid, M_SoftLimit, «CheckRx/serban», «HardLimitsMet/serban», «RxValid/serban», «badhard.1/Q», «badhard/P», «badsoft/P», «basal_rate/V», «dnil.1/Q», «getrx.1/Q», «getrx.2/Q», «getrx.2/W», «getrx.3/Q», «getrx.3/W», «max_drug_per_hour/V», «oksoft.2.1/W», «oksoft.2/Q», «oksoft.3.1/W», «oksoft.3/Q», «oksoft.4.1/W», «oksoft.4/Q», «oksoft.5.1/W», «oksoft.5/Q», «oksoft.6.1/W», «oksoft.6/Q», «oksoft.7.1/W», «oksoft.7/Q», «oksoft.8/P», «oksoft/F», «oksoft/P», «patient_bolus_rate/V», «prescription_okay/M», «soft_limit_warning/M», «square_bolus_rate/V», «vtbi/V», «yessoft.1/Q», «yessoft.2.8/P», «yessoft.2/F»] at *; (try simp only [PO.dsl_and] at *); casesm* _ ∧ _; and_intros <;> assumption)
     exact («yessoft.2.8» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hj)

theorem «tri:yessoft» (e : Env) (a : Occurrence) (h : «sem:yessoft» e a) :
    Triple («yessoft.1/Q» e) a (M_OutputRx e) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     exact reduce_succession (fun _ h => h) hst
       (span_step (span_one («tri:yessoft.1» e a1 hs1)) hc1 («tri:yessoft.2» e a2 hs2))
       hd (fun _ h => h)

theorem «tri:nosoft» (e : Env) (a : Occurrence) (h : «sem:nosoft» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:inactive» (e : Env) (a : Occurrence) (h : «sem:inactive» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:late_confirm» (e : Env) (a : Occurrence) (h : «sem:late_confirm» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:late_reject» (e : Env) (a : Occurrence) (h : «sem:late_reject» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:quit_WaitForRx» (e : Env) (a : Occurrence) (h : «sem:quit_WaitForRx» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:quit_GettingDrugRecord» (e : Env) (a : Occurrence) (h : «sem:quit_GettingDrugRecord» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:quit_OutputRx» (e : Env) (a : Occurrence) (h : «sem:quit_OutputRx» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:quit_SoftLimit» (e : Env) (a : Occurrence) (h : «sem:quit_SoftLimit» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

theorem «tri:quit_BadRx» (e : Env) (a : Occurrence) (h : «sem:quit_BadRx» e a) :
    Triple (fun _ => True) a (fun _ => True) :=
  fun _ => trivial

/-! ### Reaching each send:  a performance of each node above it, its P true when it starts,
sends, with the port's guaranty true when the send starts -/

theorem «out:getrx.4@getrx.4» (e : Env) (a : Occurrence) (h : «sem:getrx.4» e a) (hP : («getrx.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.get_drug_record (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:getrx.4@getrx» (e : Env) (a : Occurrence) (h : «sem:getrx» e a) (hP : («getrx.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.get_drug_record (effectiveEnd snd) :=
  by obtain ⟨a1, a2, a3, a4, hst, hc1, hc2, hc3, hd, hs1, hs2, hs3, hs4⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:getrx.1» e a1 hs1 p1)
     have p3 := hc2 («tri:getrx.2» e a2 hs2 p2)
     have p4 := hc3 («tri:getrx.3» e a3 hs3 p3)
     exact «out:getrx.4@getrx.4» e a4 hs4 p4

theorem «out:badhard.2@badhard.2» (e : Env) (a : Occurrence) (h : «sem:badhard.2» e a) (hP : («badhard.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.hard_limit_violated (effectiveEnd snd) :=
  ⟨a, h.2⟩

theorem «out:badhard.2@badhard» (e : Env) (a : Occurrence) (h : «sem:badhard» e a) (hP : («badhard/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.hard_limit_violated (effectiveEnd snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst ((fun t h => («badhard.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)) _ hP)
     exact «out:badhard.2@badhard.2» e a1 hs1 p1

theorem «out:oksoft.1.1@oksoft.1.1» (e : Env) (a : Occurrence) (h : «sem:oksoft.1.1» e a) (hP : («oksoft/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.prescription_okay (effectiveEnd snd) ∧ («prescription_okay/M» e) (birth snd) :=
  ⟨a, h.2, («oksoft.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:oksoft.1.1@oksoft.1» (e : Env) (a : Occurrence) (h : «sem:oksoft.1» e a) (hP : («oksoft/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.prescription_okay (effectiveEnd snd) ∧ («prescription_okay/M» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst hP
     exact «out:oksoft.1.1@oksoft.1.1» e a1 hs1 p1

theorem «out:oksoft.1.1@oksoft» (e : Env) (a : Occurrence) (h : «sem:oksoft» e a) (hP : («oksoft/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.prescription_okay (effectiveEnd snd) ∧ («prescription_okay/M» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, b4, b5, b6, b7, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hcb5, hcf5, hcb6, hcf6, hcb7, hcf7, hft, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     exact «out:oksoft.1.1@oksoft.1» e b1 hs1 (hcb1 hP)

theorem «out:oksoft.2.2@oksoft.2.2» (e : Env) (a : Occurrence) (h : «sem:oksoft.2.2» e a) (hP : («oksoft.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, («vtbi/V» e) (birth snd) :=
  ⟨a, («oksoft.2.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:oksoft.2.2@oksoft.2» (e : Env) (a : Occurrence) (h : «sem:oksoft.2» e a) (hP : («oksoft/P» e) (birth a)) :
    ∃ snd : Occurrence, («vtbi/V» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:oksoft.2.1» e a1 hs1 p1)
     exact «out:oksoft.2.2@oksoft.2.2» e a2 hs2 p2

theorem «out:oksoft.2.2@oksoft» (e : Env) (a : Occurrence) (h : «sem:oksoft» e a) (hP : («oksoft/P» e) (birth a)) :
    ∃ snd : Occurrence, («vtbi/V» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, b4, b5, b6, b7, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hcb5, hcf5, hcb6, hcf6, hcb7, hcf7, hft, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     exact «out:oksoft.2.2@oksoft.2» e b2 hs2 (hcb2 hP)

theorem «out:oksoft.3.2@oksoft.3.2» (e : Env) (a : Occurrence) (h : «sem:oksoft.3.2» e a) (hP : («oksoft.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («square_bolus_rate/V» e) (birth snd) :=
  ⟨a, («oksoft.3.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:oksoft.3.2@oksoft.3» (e : Env) (a : Occurrence) (h : «sem:oksoft.3» e a) (hP : («oksoft/P» e) (birth a)) :
    ∃ snd : Occurrence, («square_bolus_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:oksoft.3.1» e a1 hs1 p1)
     exact «out:oksoft.3.2@oksoft.3.2» e a2 hs2 p2

theorem «out:oksoft.3.2@oksoft» (e : Env) (a : Occurrence) (h : «sem:oksoft» e a) (hP : («oksoft/P» e) (birth a)) :
    ∃ snd : Occurrence, («square_bolus_rate/V» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, b4, b5, b6, b7, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hcb5, hcf5, hcb6, hcf6, hcb7, hcf7, hft, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     exact «out:oksoft.3.2@oksoft.3» e b3 hs3 (hcb3 hP)

theorem «out:oksoft.4.2@oksoft.4.2» (e : Env) (a : Occurrence) (h : «sem:oksoft.4.2» e a) (hP : («oksoft.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, («max_drug_per_hour/V» e) (birth snd) :=
  ⟨a, («oksoft.4.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:oksoft.4.2@oksoft.4» (e : Env) (a : Occurrence) (h : «sem:oksoft.4» e a) (hP : («oksoft/P» e) (birth a)) :
    ∃ snd : Occurrence, («max_drug_per_hour/V» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:oksoft.4.1» e a1 hs1 p1)
     exact «out:oksoft.4.2@oksoft.4.2» e a2 hs2 p2

theorem «out:oksoft.4.2@oksoft» (e : Env) (a : Occurrence) (h : «sem:oksoft» e a) (hP : («oksoft/P» e) (birth a)) :
    ∃ snd : Occurrence, («max_drug_per_hour/V» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, b4, b5, b6, b7, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hcb5, hcf5, hcb6, hcf6, hcb7, hcf7, hft, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     exact «out:oksoft.4.2@oksoft.4» e b4 hs4 (hcb4 hP)

theorem «out:oksoft.5.2@oksoft.5.2» (e : Env) (a : Occurrence) (h : «sem:oksoft.5.2» e a) (hP : («oksoft.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («patient_bolus_rate/V» e) (birth snd) :=
  ⟨a, («oksoft.5.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:oksoft.5.2@oksoft.5» (e : Env) (a : Occurrence) (h : «sem:oksoft.5» e a) (hP : («oksoft/P» e) (birth a)) :
    ∃ snd : Occurrence, («patient_bolus_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:oksoft.5.1» e a1 hs1 p1)
     exact «out:oksoft.5.2@oksoft.5.2» e a2 hs2 p2

theorem «out:oksoft.5.2@oksoft» (e : Env) (a : Occurrence) (h : «sem:oksoft» e a) (hP : («oksoft/P» e) (birth a)) :
    ∃ snd : Occurrence, («patient_bolus_rate/V» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, b4, b5, b6, b7, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hcb5, hcf5, hcb6, hcf6, hcb7, hcf7, hft, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     exact «out:oksoft.5.2@oksoft.5» e b5 hs5 (hcb5 hP)

theorem «out:oksoft.6.2@oksoft.6.2» (e : Env) (a : Occurrence) (h : «sem:oksoft.6.2» e a) (hP : («oksoft.6/Q» e) (birth a)) :
    ∃ snd : Occurrence, («basal_rate/V» e) (birth snd) :=
  ⟨a, («oksoft.6.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:oksoft.6.2@oksoft.6» (e : Env) (a : Occurrence) (h : «sem:oksoft.6» e a) (hP : («oksoft/P» e) (birth a)) :
    ∃ snd : Occurrence, («basal_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:oksoft.6.1» e a1 hs1 p1)
     exact «out:oksoft.6.2@oksoft.6.2» e a2 hs2 p2

theorem «out:oksoft.6.2@oksoft» (e : Env) (a : Occurrence) (h : «sem:oksoft» e a) (hP : («oksoft/P» e) (birth a)) :
    ∃ snd : Occurrence, («basal_rate/V» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, b4, b5, b6, b7, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hcb5, hcf5, hcb6, hcf6, hcb7, hcf7, hft, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     exact «out:oksoft.6.2@oksoft.6» e b6 hs6 (hcb6 hP)

theorem «out:oksoft.7.2@oksoft.7.2» (e : Env) (a : Occurrence) (h : «sem:oksoft.7.2» e a) (hP : («oksoft.7/Q» e) (birth a)) :
    ∃ snd : Occurrence, («oksoft.7/Q» e) (birth snd) :=
  ⟨a, hP⟩

theorem «out:oksoft.7.2@oksoft.7» (e : Env) (a : Occurrence) (h : «sem:oksoft.7» e a) (hP : («oksoft/P» e) (birth a)) :
    ∃ snd : Occurrence, («oksoft.7/Q» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:oksoft.7.1» e a1 hs1 p1)
     exact «out:oksoft.7.2@oksoft.7.2» e a2 hs2 p2

theorem «out:oksoft.7.2@oksoft» (e : Env) (a : Occurrence) (h : «sem:oksoft» e a) (hP : («oksoft/P» e) (birth a)) :
    ∃ snd : Occurrence, («oksoft.7/Q» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, b4, b5, b6, b7, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hcb5, hcf5, hcb6, hcf6, hcb7, hcf7, hft, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     exact «out:oksoft.7.2@oksoft.7» e b7 hs7 (hcb7 hP)

theorem «out:badsoft.2@badsoft.2» (e : Env) (a : Occurrence) (h : «sem:badsoft.2» e a) (hP : (M_SoftLimit e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.soft_limit_warning (effectiveEnd snd) ∧ («soft_limit_warning/M» e) (birth snd) :=
  ⟨a, h.2, («badsoft.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:badsoft.2@badsoft» (e : Env) (a : Occurrence) (h : «sem:badsoft» e a) (hP : («badsoft/P» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.soft_limit_warning (effectiveEnd snd) ∧ («soft_limit_warning/M» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst ((fun t h => («badsoft.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)) _ hP)
     exact «out:badsoft.2@badsoft.2» e a1 hs1 p1

theorem «out:yessoft.2.1.1@yessoft.2.1.1» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.1.1» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.prescription_okay (effectiveEnd snd) ∧ («prescription_okay/M» e) (birth snd) :=
  ⟨a, h.2, («yessoft.2.1.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:yessoft.2.1.1@yessoft.2.1» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.1» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.prescription_okay (effectiveEnd snd) ∧ («prescription_okay/M» e) (birth snd) :=
  by obtain ⟨a1, hst, hd, hs1⟩ := h
     have p1 := hst hP
     exact «out:yessoft.2.1.1@yessoft.2.1.1» e a1 hs1 p1

theorem «out:yessoft.2.1.1@yessoft.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.prescription_okay (effectiveEnd snd) ∧ («prescription_okay/M» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, b4, b5, b6, b7, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hcb5, hcf5, hcb6, hcf6, hcb7, hcf7, hft, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     exact «out:yessoft.2.1.1@yessoft.2.1» e b1 hs1 (hcb1 hP)

theorem «out:yessoft.2.1.1@yessoft» (e : Env) (a : Occurrence) (h : «sem:yessoft» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, Occurs e.prescription_okay (effectiveEnd snd) ∧ («prescription_okay/M» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:yessoft.1» e a1 hs1 p1)
     exact «out:yessoft.2.1.1@yessoft.2» e a2 hs2 p2

theorem «out:yessoft.2.2.2@yessoft.2.2.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.2.2» e a) (hP : («oksoft.2/Q» e) (birth a)) :
    ∃ snd : Occurrence, («vtbi/V» e) (birth snd) :=
  ⟨a, («yessoft.2.2.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:yessoft.2.2.2@yessoft.2.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.2» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («vtbi/V» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:yessoft.2.2.1» e a1 hs1 p1)
     exact «out:yessoft.2.2.2@yessoft.2.2.2» e a2 hs2 p2

theorem «out:yessoft.2.2.2@yessoft.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («vtbi/V» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, b4, b5, b6, b7, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hcb5, hcf5, hcb6, hcf6, hcb7, hcf7, hft, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     exact «out:yessoft.2.2.2@yessoft.2.2» e b2 hs2 (hcb2 hP)

theorem «out:yessoft.2.2.2@yessoft» (e : Env) (a : Occurrence) (h : «sem:yessoft» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («vtbi/V» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:yessoft.1» e a1 hs1 p1)
     exact «out:yessoft.2.2.2@yessoft.2» e a2 hs2 p2

theorem «out:yessoft.2.3.2@yessoft.2.3.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.3.2» e a) (hP : («oksoft.3/Q» e) (birth a)) :
    ∃ snd : Occurrence, («square_bolus_rate/V» e) (birth snd) :=
  ⟨a, («yessoft.2.3.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:yessoft.2.3.2@yessoft.2.3» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.3» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («square_bolus_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:yessoft.2.3.1» e a1 hs1 p1)
     exact «out:yessoft.2.3.2@yessoft.2.3.2» e a2 hs2 p2

theorem «out:yessoft.2.3.2@yessoft.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («square_bolus_rate/V» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, b4, b5, b6, b7, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hcb5, hcf5, hcb6, hcf6, hcb7, hcf7, hft, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     exact «out:yessoft.2.3.2@yessoft.2.3» e b3 hs3 (hcb3 hP)

theorem «out:yessoft.2.3.2@yessoft» (e : Env) (a : Occurrence) (h : «sem:yessoft» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («square_bolus_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:yessoft.1» e a1 hs1 p1)
     exact «out:yessoft.2.3.2@yessoft.2» e a2 hs2 p2

theorem «out:yessoft.2.4.2@yessoft.2.4.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.4.2» e a) (hP : («oksoft.4/Q» e) (birth a)) :
    ∃ snd : Occurrence, («max_drug_per_hour/V» e) (birth snd) :=
  ⟨a, («yessoft.2.4.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:yessoft.2.4.2@yessoft.2.4» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.4» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («max_drug_per_hour/V» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:yessoft.2.4.1» e a1 hs1 p1)
     exact «out:yessoft.2.4.2@yessoft.2.4.2» e a2 hs2 p2

theorem «out:yessoft.2.4.2@yessoft.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («max_drug_per_hour/V» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, b4, b5, b6, b7, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hcb5, hcf5, hcb6, hcf6, hcb7, hcf7, hft, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     exact «out:yessoft.2.4.2@yessoft.2.4» e b4 hs4 (hcb4 hP)

theorem «out:yessoft.2.4.2@yessoft» (e : Env) (a : Occurrence) (h : «sem:yessoft» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («max_drug_per_hour/V» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:yessoft.1» e a1 hs1 p1)
     exact «out:yessoft.2.4.2@yessoft.2» e a2 hs2 p2

theorem «out:yessoft.2.5.2@yessoft.2.5.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.5.2» e a) (hP : («oksoft.5/Q» e) (birth a)) :
    ∃ snd : Occurrence, («patient_bolus_rate/V» e) (birth snd) :=
  ⟨a, («yessoft.2.5.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:yessoft.2.5.2@yessoft.2.5» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.5» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («patient_bolus_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:yessoft.2.5.1» e a1 hs1 p1)
     exact «out:yessoft.2.5.2@yessoft.2.5.2» e a2 hs2 p2

theorem «out:yessoft.2.5.2@yessoft.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («patient_bolus_rate/V» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, b4, b5, b6, b7, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hcb5, hcf5, hcb6, hcf6, hcb7, hcf7, hft, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     exact «out:yessoft.2.5.2@yessoft.2.5» e b5 hs5 (hcb5 hP)

theorem «out:yessoft.2.5.2@yessoft» (e : Env) (a : Occurrence) (h : «sem:yessoft» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («patient_bolus_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:yessoft.1» e a1 hs1 p1)
     exact «out:yessoft.2.5.2@yessoft.2» e a2 hs2 p2

theorem «out:yessoft.2.6.2@yessoft.2.6.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.6.2» e a) (hP : («oksoft.6/Q» e) (birth a)) :
    ∃ snd : Occurrence, («basal_rate/V» e) (birth snd) :=
  ⟨a, («yessoft.2.6.2.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume _) hP)⟩

theorem «out:yessoft.2.6.2@yessoft.2.6» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.6» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («basal_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:yessoft.2.6.1» e a1 hs1 p1)
     exact «out:yessoft.2.6.2@yessoft.2.6.2» e a2 hs2 p2

theorem «out:yessoft.2.6.2@yessoft.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («basal_rate/V» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, b4, b5, b6, b7, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hcb5, hcf5, hcb6, hcf6, hcb7, hcf7, hft, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     exact «out:yessoft.2.6.2@yessoft.2.6» e b6 hs6 (hcb6 hP)

theorem «out:yessoft.2.6.2@yessoft» (e : Env) (a : Occurrence) (h : «sem:yessoft» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («basal_rate/V» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:yessoft.1» e a1 hs1 p1)
     exact «out:yessoft.2.6.2@yessoft.2» e a2 hs2 p2

theorem «out:yessoft.2.7.2@yessoft.2.7.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.7.2» e a) (hP : («oksoft.7/Q» e) (birth a)) :
    ∃ snd : Occurrence, («oksoft.7/Q» e) (birth snd) :=
  ⟨a, hP⟩

theorem «out:yessoft.2.7.2@yessoft.2.7» (e : Env) (a : Occurrence) (h : «sem:yessoft.2.7» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («oksoft.7/Q» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:yessoft.2.7.1» e a1 hs1 p1)
     exact «out:yessoft.2.7.2@yessoft.2.7.2» e a2 hs2 p2

theorem «out:yessoft.2.7.2@yessoft.2» (e : Env) (a : Occurrence) (h : «sem:yessoft.2» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («oksoft.7/Q» e) (birth snd) :=
  by obtain ⟨b1, b2, b3, b4, b5, b6, b7, hcb1, hcf1, hcb2, hcf2, hcb3, hcf3, hcb4, hcf4, hcb5, hcf5, hcb6, hcf6, hcb7, hcf7, hft, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := h
     exact «out:yessoft.2.7.2@yessoft.2.7» e b7 hs7 (hcb7 hP)

theorem «out:yessoft.2.7.2@yessoft» (e : Env) (a : Occurrence) (h : «sem:yessoft» e a) (hP : («yessoft.1/Q» e) (birth a)) :
    ∃ snd : Occurrence, («oksoft.7/Q» e) (birth snd) :=
  by obtain ⟨a1, a2, hst, hc1, hd, hs1, hs2⟩ := h
     have p1 := hst hP
     have p2 := hc1 («tri:yessoft.1» e a1 hs1 p1)
     exact «out:yessoft.2.7.2@yessoft.2» e a2 hs2 p2

end

/-! ## Its state machine -/

inductive State | powerOn | WaitForRx | GettingDrugRecord | CheckRx | BadRx | RxValid | HardLimitsMet | OutputRx | SoftLimit | Done

inductive Trans
  | go
  | getrx
  | getdr
  | dnil
  | check
  | badrx
  | okhard
  | badhard
  | oksoft
  | badsoft
  | yessoft
  | nosoft
  | inactive
  | late_confirm
  | late_reject
  | quit_WaitForRx
  | quit_GettingDrugRecord
  | quit_OutputRx
  | quit_SoftLimit
  | quit_BadRx

def assertion (e : Env) : State → Condition
  | .powerOn => (fun _ => True)
  | .WaitForRx => (fun _ => True)
  | .GettingDrugRecord => (fun _ => True)
  | .CheckRx => (fun _ => True)
  | .BadRx => (M_BadRx e)
  | .RxValid => (M_RxValid e)
  | .HardLimitsMet => (M_HardLimitsMet e)
  | .OutputRx => (M_OutputRx e)
  | .SoftLimit => (M_SoftLimit e)
  | .Done => (fun _ => True)

def source : Trans → State
  | .go => .powerOn
  | .getrx => .WaitForRx
  | .getdr => .GettingDrugRecord
  | .dnil => .GettingDrugRecord
  | .check => .CheckRx
  | .badrx => .CheckRx
  | .okhard => .RxValid
  | .badhard => .RxValid
  | .oksoft => .HardLimitsMet
  | .badsoft => .HardLimitsMet
  | .yessoft => .SoftLimit
  | .nosoft => .SoftLimit
  | .inactive => .SoftLimit
  | .late_confirm => .WaitForRx
  | .late_reject => .WaitForRx
  | .quit_WaitForRx => .WaitForRx
  | .quit_GettingDrugRecord => .GettingDrugRecord
  | .quit_OutputRx => .OutputRx
  | .quit_SoftLimit => .SoftLimit
  | .quit_BadRx => .BadRx

def target : Trans → State
  | .go => .WaitForRx
  | .getrx => .GettingDrugRecord
  | .getdr => .CheckRx
  | .dnil => .BadRx
  | .check => .RxValid
  | .badrx => .BadRx
  | .okhard => .HardLimitsMet
  | .badhard => .BadRx
  | .oksoft => .OutputRx
  | .badsoft => .SoftLimit
  | .yessoft => .OutputRx
  | .nosoft => .WaitForRx
  | .inactive => .WaitForRx
  | .late_confirm => .WaitForRx
  | .late_reject => .WaitForRx
  | .quit_WaitForRx => .Done
  | .quit_GettingDrugRecord => .Done
  | .quit_OutputRx => .Done
  | .quit_SoftLimit => .Done
  | .quit_BadRx => .Done

def condition (e : Env) : Trans → Occurrence → Condition
  | .go, _ => (fun _ => True)
  | .getrx, o => (X_getrx e o)
  | .getdr, o => (X_getdr e o)
  | .dnil, o => (X_dnil e o)
  | .check, _ => (X_check e)
  | .badrx, _ => (X_badrx e)
  | .okhard, _ => (X_okhard e)
  | .badhard, _ => (X_badhard e)
  | .oksoft, _ => (X_oksoft e)
  | .badsoft, _ => (X_badsoft e)
  | .yessoft, o => (X_yessoft e o)
  | .nosoft, o => (X_nosoft e o)
  | .inactive, o => (X_inactive e o)
  | .late_confirm, o => (X_late_confirm e o)
  | .late_reject, o => (X_late_reject e o)
  | .quit_WaitForRx, o => (X_quit_WaitForRx e o)
  | .quit_GettingDrugRecord, o => (X_quit_GettingDrugRecord e o)
  | .quit_OutputRx, o => (X_quit_OutputRx e o)
  | .quit_SoftLimit, o => (X_quit_SoftLimit e o)
  | .quit_BadRx, o => (X_quit_BadRx e o)

def complete : State → Prop
  | .powerOn => False
  | .WaitForRx => True
  | .GettingDrugRecord => True
  | .CheckRx => False
  | .BadRx => True
  | .RxValid => False
  | .HardLimitsMet => False
  | .OutputRx => True
  | .SoftLimit => True
  | .Done => False

def execution : State → Prop
  | .powerOn => True
  | .WaitForRx => False
  | .GettingDrugRecord => False
  | .CheckRx => True
  | .BadRx => False
  | .RxValid => True
  | .HardLimitsMet => True
  | .OutputRx => False
  | .SoftLimit => False
  | .Done => False

/-- What a performance `a` of each transition does:  its effect `eff`, what its precondition
gives at the dispatch carried to `eff`'s start, and what each of `eff`'s actions does. -/
def performs (e : Env) : Trans → Occurrence → Occurrence → Prop
  | .go, _, _ => True
  | .getrx, _, a => ∃ eff : Occurrence, CarryTest («getrx.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:getrx» e eff
  | .getdr, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:getdr» e eff
  | .dnil, _, a => ∃ eff : Occurrence, CarryTest («dnil.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:dnil» e eff
  | .check, _, a => (M_RxValid e) (birth a) → (M_RxValid e) (effectiveEnd a)
  | .badrx, _, a => (M_BadRx e) (birth a) → (M_BadRx e) (effectiveEnd a)
  | .okhard, _, a => (M_HardLimitsMet e) (birth a) → (M_HardLimitsMet e) (effectiveEnd a)
  | .badhard, _, a => ∃ eff : Occurrence, CarryTest («badhard/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:badhard» e eff
  | .oksoft, _, a => ∃ eff : Occurrence, CarryTest («oksoft/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:oksoft» e eff
  | .badsoft, _, a => ∃ eff : Occurrence, CarryTest («badsoft/P» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:badsoft» e eff
  | .yessoft, _, a => ∃ eff : Occurrence, CarryTest («yessoft.1/Q» e) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:yessoft» e eff
  | .nosoft, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:nosoft» e eff
  | .inactive, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:inactive» e eff
  | .late_confirm, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:late_confirm» e eff
  | .late_reject, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:late_reject» e eff
  | .quit_WaitForRx, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:quit_WaitForRx» e eff
  | .quit_GettingDrugRecord, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:quit_GettingDrugRecord» e eff
  | .quit_OutputRx, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:quit_OutputRx» e eff
  | .quit_SoftLimit, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:quit_SoftLimit» e eff
  | .quit_BadRx, _, a => ∃ eff : Occurrence, CarryTest (fun _ => True) a eff ∧
      effectiveEnd eff = effectiveEnd a ∧ «sem:quit_BadRx» e eff

/-- Prescription_Checker.i's state machine as `PO.Machine` sees it. -/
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

open PC_2.Prescription_Checker.i in
theorem vc_transition (e : Env) (τ : Trans) (o a : Occurrence) (hp : performs e τ o a) :
    Triple ((machine e).pre τ o) a (assertion e (target τ)) := by
  cases τ
  · -- go:  powerOn -> WaitForRx
    exact triple_no_effect (fun _ => trivial) (fun _ _ => trivial)
  · -- getrx:  WaitForRx -> GettingDrugRecord
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.getrx o t → («getrx.1/Q» e) t := fun t h => («getrx.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:getrx» e eff hs (hc (hpre _ hP))
  · -- getdr:  GettingDrugRecord -> CheckRx
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.getdr o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:getdr» e eff hs (hc (hpre _ hP))
  · -- dnil:  GettingDrugRecord -> BadRx
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.dnil o t → («dnil.1/Q» e) t := fun t h => («dnil.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
    exact fun hP => he ▸ «tri:dnil» e eff hs (hc (hpre _ hP))
  · -- check:  CheckRx -> RxValid
    exact triple_no_effect hp (fun t h => (check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2))
  · -- badrx:  CheckRx -> BadRx
    exact triple_no_effect hp (fun t h => (badrx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2))
  · -- okhard:  RxValid -> HardLimitsMet
    exact triple_no_effect hp (fun t h => (okhard _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h))
  · -- badhard:  RxValid -> BadRx
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.badhard o t → («badhard/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:badhard» e eff hs (hc (hpre _ hP))
  · -- oksoft:  HardLimitsMet -> OutputRx
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.oksoft o t → («oksoft/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:oksoft» e eff hs (hc (hpre _ hP))
  · -- badsoft:  HardLimitsMet -> SoftLimit
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.badsoft o t → («badsoft/P» e) t := fun t h => h
    exact fun hP => he ▸ «tri:badsoft» e eff hs (hc (hpre _ hP))
  · -- yessoft:  SoftLimit -> OutputRx
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.yessoft o t → («yessoft.1/Q» e) t := fun t h => («yessoft.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
    exact fun hP => he ▸ «tri:yessoft» e eff hs (hc (hpre _ hP))
  · -- nosoft:  SoftLimit -> WaitForRx
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.nosoft o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:nosoft» e eff hs (hc (hpre _ hP))
  · -- inactive:  SoftLimit -> WaitForRx
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.inactive o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:inactive» e eff hs (hc (hpre _ hP))
  · -- late_confirm:  WaitForRx -> WaitForRx
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.late_confirm o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:late_confirm» e eff hs (hc (hpre _ hP))
  · -- late_reject:  WaitForRx -> WaitForRx
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.late_reject o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:late_reject» e eff hs (hc (hpre _ hP))
  · -- quit_WaitForRx:  WaitForRx -> Done
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.quit_WaitForRx o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:quit_WaitForRx» e eff hs (hc (hpre _ hP))
  · -- quit_GettingDrugRecord:  GettingDrugRecord -> Done
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.quit_GettingDrugRecord o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:quit_GettingDrugRecord» e eff hs (hc (hpre _ hP))
  · -- quit_OutputRx:  OutputRx -> Done
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.quit_OutputRx o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:quit_OutputRx» e eff hs (hc (hpre _ hP))
  · -- quit_SoftLimit:  SoftLimit -> Done
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.quit_SoftLimit o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:quit_SoftLimit» e eff hs (hc (hpre _ hP))
  · -- quit_BadRx:  BadRx -> Done
    obtain ⟨eff, hc, he, hs⟩ := hp
    have hpre : ∀ t, (machine e).pre Trans.quit_BadRx o t → (fun _ => True) t := fun t h => trivial
    exact fun hP => he ▸ «tri:quit_BadRx» e eff hs (hc (hpre _ hP))

open PC_2.Prescription_Checker.i in
/-- Prescription_Checker.i's verification conditions hold. -/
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
    · exact hs.elim
    · trivial
    · trivial
    · exact hs.elim
  serban s hs t hM := by
    cases s
    · exact ⟨.go, rfl, fun _ => trivial⟩
    · exact hs.elim
    · exact hs.elim
    · have h : («CheckRx/serban» e) t := (CheckRx_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t))
      rcases h with h | h
      · exact ⟨.check, rfl, fun _ => h⟩
      · exact ⟨.badrx, rfl, fun _ => h⟩
    · exact hs.elim
    · have h : («RxValid/serban» e) t := (RxValid_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h
      · exact ⟨.okhard, rfl, fun _ => h⟩
      · exact ⟨.badhard, rfl, fun _ => h⟩
    · have h : («HardLimitsMet/serban» e) t := (HardLimitsMet_serban _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) hM)
      rcases h with h | h
      · exact ⟨.oksoft, rfl, fun _ => h⟩
      · exact ⟨.badsoft, rfl, fun _ => h⟩
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim

/-- **Prescription_Checker.i is correct.**  Every run of its state machine (`PO.Run`) that starts in `powerOn`
with its assertion true is correct (`PO.Correct`). -/
theorem PC_correct (e : Env) {n : ℕ} (r : Run (machine e) n)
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

open PC_2.Prescription_Checker.i in
/-- Whenever `getrx` is taken, its send `getrx.4` via `get_drug_record` is performed, (`get_drug_record` has no guaranty). -/
theorem «sends:getrx.4» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.getrx) :
    ∃ snd : Occurrence, Occurs e.get_drug_record (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.getrx (r.stateOcc i) t → («getrx.1/Q» e) t := fun t h => («getrx.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h.2)
  exact «out:getrx.4@getrx» e eff hs (hc (hpre _ hP))

open PC_2.Prescription_Checker.i in
/-- Whenever `badhard` is taken, its send `badhard.2` via `hard_limit_violated` is performed, (`hard_limit_violated` has no guaranty). -/
theorem «sends:badhard.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.badhard) :
    ∃ snd : Occurrence, Occurs e.hard_limit_violated (effectiveEnd snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.badhard (r.stateOcc i) t → («badhard/P» e) t := fun t h => h
  exact «out:badhard.2@badhard» e eff hs (hc (hpre _ hP))

open PC_2.Prescription_Checker.i in
/-- Whenever `oksoft` is taken, its send `oksoft.1.1` via `prescription_okay` is performed, with `prescription_okay`'s guaranty true when it starts. -/
theorem «sends:oksoft.1.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.oksoft) :
    ∃ snd : Occurrence, Occurs e.prescription_okay (effectiveEnd snd) ∧ («prescription_okay/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.oksoft (r.stateOcc i) t → («oksoft/P» e) t := fun t h => h
  exact «out:oksoft.1.1@oksoft» e eff hs (hc (hpre _ hP))

open PC_2.Prescription_Checker.i in
/-- Whenever `oksoft` is taken, its send `oksoft.2.2` via `vtbi` is performed, with `vtbi`'s guaranties and value true when it starts. -/
theorem «sends:oksoft.2.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.oksoft) :
    ∃ snd : Occurrence, («vtbi/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.oksoft (r.stateOcc i) t → («oksoft/P» e) t := fun t h => h
  exact «out:oksoft.2.2@oksoft» e eff hs (hc (hpre _ hP))

open PC_2.Prescription_Checker.i in
/-- Whenever `oksoft` is taken, its send `oksoft.3.2` via `square_bolus_rate` is performed, with `square_bolus_rate`'s guaranties and value true when it starts. -/
theorem «sends:oksoft.3.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.oksoft) :
    ∃ snd : Occurrence, («square_bolus_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.oksoft (r.stateOcc i) t → («oksoft/P» e) t := fun t h => h
  exact «out:oksoft.3.2@oksoft» e eff hs (hc (hpre _ hP))

open PC_2.Prescription_Checker.i in
/-- Whenever `oksoft` is taken, its send `oksoft.4.2` via `max_drug_per_hour` is performed, with `max_drug_per_hour`'s guaranties and value true when it starts. -/
theorem «sends:oksoft.4.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.oksoft) :
    ∃ snd : Occurrence, («max_drug_per_hour/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.oksoft (r.stateOcc i) t → («oksoft/P» e) t := fun t h => h
  exact «out:oksoft.4.2@oksoft» e eff hs (hc (hpre _ hP))

open PC_2.Prescription_Checker.i in
/-- Whenever `oksoft` is taken, its send `oksoft.5.2` via `patient_bolus_rate` is performed, with `patient_bolus_rate`'s guaranties and value true when it starts. -/
theorem «sends:oksoft.5.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.oksoft) :
    ∃ snd : Occurrence, («patient_bolus_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.oksoft (r.stateOcc i) t → («oksoft/P» e) t := fun t h => h
  exact «out:oksoft.5.2@oksoft» e eff hs (hc (hpre _ hP))

open PC_2.Prescription_Checker.i in
/-- Whenever `oksoft` is taken, its send `oksoft.6.2` via `basal_rate` is performed, with `basal_rate`'s guaranties and value true when it starts. -/
theorem «sends:oksoft.6.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.oksoft) :
    ∃ snd : Occurrence, («basal_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.oksoft (r.stateOcc i) t → («oksoft/P» e) t := fun t h => h
  exact «out:oksoft.6.2@oksoft» e eff hs (hc (hpre _ hP))

open PC_2.Prescription_Checker.i in
/-- Whenever `oksoft` is taken, its send `oksoft.7.2` via `minimum_time_between_bolus` is performed, with `minimum_time_between_bolus`'s guaranties and value true when it starts. -/
theorem «sends:oksoft.7.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.oksoft) :
    ∃ snd : Occurrence, («oksoft.7/Q» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.oksoft (r.stateOcc i) t → («oksoft/P» e) t := fun t h => h
  exact «out:oksoft.7.2@oksoft» e eff hs (hc (hpre _ hP))

open PC_2.Prescription_Checker.i in
/-- Whenever `badsoft` is taken, its send `badsoft.2` via `soft_limit_warning` is performed, with `soft_limit_warning`'s guaranty true when it starts. -/
theorem «sends:badsoft.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.badsoft) :
    ∃ snd : Occurrence, Occurs e.soft_limit_warning (effectiveEnd snd) ∧ («soft_limit_warning/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.badsoft (r.stateOcc i) t → («badsoft/P» e) t := fun t h => h
  exact «out:badsoft.2@badsoft» e eff hs (hc (hpre _ hP))

open PC_2.Prescription_Checker.i in
/-- Whenever `yessoft` is taken, its send `yessoft.2.1.1` via `prescription_okay` is performed, with `prescription_okay`'s guaranty true when it starts. -/
theorem «sends:yessoft.2.1.1» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.yessoft) :
    ∃ snd : Occurrence, Occurs e.prescription_okay (effectiveEnd snd) ∧ («prescription_okay/M» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.yessoft (r.stateOcc i) t → («yessoft.1/Q» e) t := fun t h => («yessoft.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:yessoft.2.1.1@yessoft» e eff hs (hc (hpre _ hP))

open PC_2.Prescription_Checker.i in
/-- Whenever `yessoft` is taken, its send `yessoft.2.2.2` via `vtbi` is performed, with `vtbi`'s guaranties and value true when it starts. -/
theorem «sends:yessoft.2.2.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.yessoft) :
    ∃ snd : Occurrence, («vtbi/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.yessoft (r.stateOcc i) t → («yessoft.1/Q» e) t := fun t h => («yessoft.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:yessoft.2.2.2@yessoft» e eff hs (hc (hpre _ hP))

open PC_2.Prescription_Checker.i in
/-- Whenever `yessoft` is taken, its send `yessoft.2.3.2` via `square_bolus_rate` is performed, with `square_bolus_rate`'s guaranties and value true when it starts. -/
theorem «sends:yessoft.2.3.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.yessoft) :
    ∃ snd : Occurrence, («square_bolus_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.yessoft (r.stateOcc i) t → («yessoft.1/Q» e) t := fun t h => («yessoft.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:yessoft.2.3.2@yessoft» e eff hs (hc (hpre _ hP))

open PC_2.Prescription_Checker.i in
/-- Whenever `yessoft` is taken, its send `yessoft.2.4.2` via `max_drug_per_hour` is performed, with `max_drug_per_hour`'s guaranties and value true when it starts. -/
theorem «sends:yessoft.2.4.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.yessoft) :
    ∃ snd : Occurrence, («max_drug_per_hour/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.yessoft (r.stateOcc i) t → («yessoft.1/Q» e) t := fun t h => («yessoft.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:yessoft.2.4.2@yessoft» e eff hs (hc (hpre _ hP))

open PC_2.Prescription_Checker.i in
/-- Whenever `yessoft` is taken, its send `yessoft.2.5.2` via `patient_bolus_rate` is performed, with `patient_bolus_rate`'s guaranties and value true when it starts. -/
theorem «sends:yessoft.2.5.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.yessoft) :
    ∃ snd : Occurrence, («patient_bolus_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.yessoft (r.stateOcc i) t → («yessoft.1/Q» e) t := fun t h => («yessoft.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:yessoft.2.5.2@yessoft» e eff hs (hc (hpre _ hP))

open PC_2.Prescription_Checker.i in
/-- Whenever `yessoft` is taken, its send `yessoft.2.6.2` via `basal_rate` is performed, with `basal_rate`'s guaranties and value true when it starts. -/
theorem «sends:yessoft.2.6.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.yessoft) :
    ∃ snd : Occurrence, («basal_rate/V» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.yessoft (r.stateOcc i) t → («yessoft.1/Q» e) t := fun t h => («yessoft.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:yessoft.2.6.2@yessoft» e eff hs (hc (hpre _ hP))

open PC_2.Prescription_Checker.i in
/-- Whenever `yessoft` is taken, its send `yessoft.2.7.2` via `minimum_time_between_bolus` is performed, with `minimum_time_between_bolus`'s guaranties and value true when it starts. -/
theorem «sends:yessoft.2.7.2» (e : Env) {n : ℕ} (r : Run (machine e) n)
    (hinit : 0 < n → r.state 0 = State.powerOn ∧ assertion e .powerOn (birth (r.perf 0)))
    {i : ℕ} (hi : i < n) (hτ : r.step i = Trans.yessoft) :
    ∃ snd : Occurrence, («oksoft.7/Q» e) (birth snd) := by
  have hp := r.performs i hi
  have hP : (machine e).pre (r.step i) (r.stateOcc i) (birth (r.perf i)) :=
    ⟨by rw [r.source_step i hi]; exact (PC_correct e r hinit).assertion i hi, r.taken i hi⟩
  rw [hτ] at hp hP
  obtain ⟨eff, hc, he, hs⟩ := hp
  have hpre : ∀ t, (machine e).pre Trans.yessoft (r.stateOcc i) t → («yessoft.1/Q» e) t := fun t h => («yessoft.1.1» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e.assume t) h)
  exact «out:yessoft.2.7.2@yessoft» e eff hs (hc (hpre _ hP))

end PC
