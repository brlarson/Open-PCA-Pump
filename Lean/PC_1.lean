import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# PC_1:  PC_0.po with successions reduced

Generated from `PC_1.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace PC_1.Prescription_Checker.i

/-- Prescription_Checker.i: Serban's Theorem:  disjunction of execute conditions leaving state CheckRx, <<M(CheckRx)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1047] << true >>
S [1047] ->
Q [1113] << (((I[[Prescription_Checker::myRx::code,now]] =
                I[[Prescription_Checker::myDrugRecord::code,now]])
                and (I[[Prescription_Checker::myRx::drug_name,now]] =
                I[[Prescription_Checker::myDrugRecord::name,now]]))
                and (I[[Prescription_Checker::myRx::concentration,now]] =
                I[[Prescription_Checker::myDrugRecord::concentration,now]]))
            or (not (((I[[Prescription_Checker::myRx::code,now]] =
                I[[Prescription_Checker::myDrugRecord::code,now]])
                and (I[[Prescription_Checker::myRx::drug_name,now]] =
                I[[Prescription_Checker::myDrugRecord::name,now]]))
                and (I[[Prescription_Checker::myRx::concentration,now]] =
                I[[Prescription_Checker::myDrugRecord::concentration,now]]))) >>
``` -/
theorem CheckRx_serban :
    holds (cond% << CheckRx_serban : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    ((((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
      I[[Prescription_Checker::myDrugRecord::code,now]] and I[[Prescription_Checker::myRx::drug_name,now]] =
      I[[Prescription_Checker::myDrugRecord::name,now]] and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))
      and (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < valNat(I[[iPCA_Properties::Drug_Library_Size,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]])
      and (I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]))
      and (I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]]))
      or (not (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]])
      and (I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]))
      and (I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])))) >>) := by
  simp only [holds, id]; intros
  -- a guard or its negation
  exact Classical.em _

/-- Prescription_Checker.i: Serban's Theorem:  disjunction of execute conditions leaving state RxValid, <<M(RxValid)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1049] << Rx_VALID() >>
S [1048] ->
Q [1125] << ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
            or (not ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))) >>
``` -/
theorem RxValid_serban :
    holds (cond% << RxValid_serban : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    ((((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
      I[[Prescription_Checker::myDrugRecord::code,now]] and I[[Prescription_Checker::myRx::drug_name,now]] =
      I[[Prescription_Checker::myDrugRecord::name,now]] and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))
      and (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < valNat(I[[iPCA_Properties::Drug_Library_Size,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]]))
    implies
    (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      or (not ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))))) >>) := by
  simp only [holds, id]; intros
  -- a guard or its negation
  exact Classical.em _

/-- Prescription_Checker.i: Serban's Theorem:  disjunction of execute conditions leaving state HardLimitsMet, <<M(HardLimitsMet)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1051] << Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >>
S [1050] ->
Q [1143] << ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
            or (not ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))) >>
``` -/
theorem HardLimitsMet_serban :
    holds (cond% << HardLimitsMet_serban : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    ((((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
      I[[Prescription_Checker::myDrugRecord::code,now]] and I[[Prescription_Checker::myRx::drug_name,now]] =
      I[[Prescription_Checker::myDrugRecord::name,now]] and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))
      and (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < valNat(I[[iPCA_Properties::Drug_Library_Size,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and ((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
      I[[Prescription_Checker::myDrugRecord::code,now]] and I[[Prescription_Checker::myRx::drug_name,now]] =
      I[[Prescription_Checker::myDrugRecord::name,now]] and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))
      and (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
    implies
    (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
      or (not ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))) >>) := by
  simp only [holds, id]; intros
  -- a guard or its negation
  exact Classical.em _

/-! ### Prescription_Checker.i::getrx.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for getrx

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::getrx
By: reduce succession
P [1072] << (check_prescription@now and (exists v~Item that
                                           v in
                                             I[[check_prescription::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(WaitForRx) ., now are
                   not ((check_prescription@u and (exists v~Item that
                         v in I[[check_prescription::incomingBuffer::elements,u]]))
                             or (quit@u and (exists v~Item that
                                               v in I[[quit::incomingBuffer::elements,u]])))) >>
S [1077] accept AadlEvent via check_prescription
Q [1078] << check_prescription@now >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::getrx.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::getrx.2

Prescription_Checker.i: <<Q1>> S2 <<Q2>> in sequential composition for getrx

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::getrx
By: reduce succession
P [1078] << check_prescription@now >>
S [1079] assign myRx := prescription.itm.value
Q [1080] << AXIOM_Rx_DRUG_CODE() >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::getrx.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::getrx.3

Prescription_Checker.i: <<Q2>> S3 <<Q3>> in sequential composition for getrx

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::getrx
By: reduce succession
P [1080] << AXIOM_Rx_DRUG_CODE() >>
S [1081] assign get_drug_record.itm.value := myRx.code
Q [1082] << AXIOM_Rx_DRUG_CODE() and I[[get_drug_record::itm::value,now]] =
                I[[iPCA_Assertions::DRUG_CODE,now]] >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::getrx.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::getrx.4

Prescription_Checker.i: <<Q3>> S4 <<Q>> in sequential composition for getrx

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::getrx
By: reduce succession
P [1082] << AXIOM_Rx_DRUG_CODE() and I[[get_drug_record::itm::value,now]] =
                I[[iPCA_Assertions::DRUG_CODE,now]] >>
S [1084] send get_drug_record.itm via get_drug_record
Q [1046] << true >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::getrx.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::getdr.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for getdr

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::getdr
By: reduce succession
P [1089] << (the_drug_record@now and (exists v~Item that
                                        v in I[[the_drug_record::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(GettingDrugRecord) ., now are
                   not ((the_drug_record@u and (exists v~Item that
                                                  v in
                                                  I[[the_drug_record::incomingBuffer::elements,u]]))
                                                      or
                                                      (drug_not_in_library@u and (exists v~Item that
                                                            v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                                or (quit@u and (exists v~Item that
                                                                      v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                          >>
S [1094] accept AadlEvent via the_drug_record
Q [1095] << the_drug_record@now >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::getdr.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::getdr.2

Prescription_Checker.i: <<Q1>> S2 <<Q2>> in sequential composition for getdr

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::getdr
By: reduce succession
P [1095] << the_drug_record@now >>
S [1096] assign myDrugRecord := the_drug_record.itm.value
Q [1097] << DRUG_RECORD_HAS_CODE() >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::getdr.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::dnil.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for dnil

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::dnil
By: reduce succession
P [1102] << (drug_not_in_library@now and (exists v~Item that
                                            v in
                                            I[[drug_not_in_library::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(GettingDrugRecord) ., now are
                   not ((the_drug_record@u and (exists v~Item that
                                                  v in
                                                  I[[the_drug_record::incomingBuffer::elements,u]]))
                                                      or
                                                      (drug_not_in_library@u and (exists v~Item that
                                                            v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                                or (quit@u and (exists v~Item that
                                                                      v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                          >>
S [1107] accept AadlEvent via drug_not_in_library
Q [1108] << drug_not_in_library@now >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::dnil.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Prescription_Checker.i: <<Q1>> -> <<Q>> in sequential composition for dnil

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::dnil
By: reduce succession
P [1108] << drug_not_in_library@now >>
S [1109] ->
Q [1060] << NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) or not Rx_VALID()
                or HARD_LIMIT_VIOLATED() or (SOFT_LIMIT_VIOLATED()
                and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false) >>
``` -/
theorem «dnil.2» :
    holds (cond% << dnil_2 : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    ((((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
      I[[Prescription_Checker::myDrugRecord::code,now]] and I[[Prescription_Checker::myRx::drug_name,now]] =
      I[[Prescription_Checker::myDrugRecord::name,now]] and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))
      and (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < valNat(I[[iPCA_Properties::Drug_Library_Size,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((drug_not_in_library@now)
    implies
    ((not (exists j~Nat that j < valNat(I[[iPCA_Properties::Drug_Library_Size,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))
      or not (I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      or (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      or ((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
      and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- no drug found (drug_not_in_library's assumption)
  exact Or.inl (hA.2.2.2.2.1 hP)

/-- Prescription_Checker.i: <<M(CheckRx) and x>> -> <<M(RxValid)>> for check: CheckRx-[x]->RxValid{}

`P implies Q` at every instant `now`.

```
P [1113] << ((I[[Prescription_Checker::myRx::code,now]] =
                I[[Prescription_Checker::myDrugRecord::code,now]])
                and (I[[Prescription_Checker::myRx::drug_name,now]] =
                I[[Prescription_Checker::myDrugRecord::name,now]]))
                and (I[[Prescription_Checker::myRx::concentration,now]] =
                I[[Prescription_Checker::myDrugRecord::concentration,now]]) >>
S [1113] ->
Q [1049] << Rx_VALID() >>
``` -/
theorem check :
    holds (cond% << check : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    ((((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
      I[[Prescription_Checker::myDrugRecord::code,now]] and I[[Prescription_Checker::myRx::drug_name,now]] =
      I[[Prescription_Checker::myDrugRecord::name,now]] and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))
      and (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < valNat(I[[iPCA_Properties::Drug_Library_Size,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]])
      and (I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]))
      and (I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]]))
    implies
    ((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- Rx_VALID() is the guard
  exact ⟨hP.1.1, hP.1.2, hP.2⟩

/-- Prescription_Checker.i: <<M(CheckRx) and x>> -> <<M(BadRx)>> for badrx: CheckRx-[x]->BadRx{}

`P implies Q` at every instant `now`.

```
P [1119] << not (((I[[Prescription_Checker::myRx::code,now]] =
                I[[Prescription_Checker::myDrugRecord::code,now]])
                and (I[[Prescription_Checker::myRx::drug_name,now]] =
                I[[Prescription_Checker::myDrugRecord::name,now]]))
                and (I[[Prescription_Checker::myRx::concentration,now]] =
                I[[Prescription_Checker::myDrugRecord::concentration,now]])) >>
S [1119] ->
Q [1060] << NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) or not Rx_VALID()
                or HARD_LIMIT_VIOLATED() or (SOFT_LIMIT_VIOLATED()
                and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false) >>
``` -/
theorem badrx :
    holds (cond% << badrx : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    ((((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
      I[[Prescription_Checker::myDrugRecord::code,now]] and I[[Prescription_Checker::myRx::drug_name,now]] =
      I[[Prescription_Checker::myDrugRecord::name,now]] and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))
      and (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < valNat(I[[iPCA_Properties::Drug_Library_Size,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((not (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]])
      and (I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]))
      and (I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])))
    implies
    ((not (exists j~Nat that j < valNat(I[[iPCA_Properties::Drug_Library_Size,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))
      or not (I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      or (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      or ((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
      and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- not Rx_VALID(), the guard
  exact Or.inr (Or.inl fun h => hP ⟨⟨h.1, h.2.1⟩, h.2.2⟩)

/-- Prescription_Checker.i: <<M(RxValid) and x>> -> <<M(HardLimitsMet)>> for okhard: RxValid-[x]->HardLimitsMet{}

`P implies Q` at every instant `now`.

```
P [1049] << Rx_VALID()
            and ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]]))) >>
S [1125] ->
Q [1051] << Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >>
``` -/
theorem okhard :
    holds (cond% << okhard : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    ((((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
      I[[Prescription_Checker::myDrugRecord::code,now]] and I[[Prescription_Checker::myRx::drug_name,now]] =
      I[[Prescription_Checker::myDrugRecord::name,now]] and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))
      and (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < valNat(I[[iPCA_Properties::Drug_Library_Size,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]]))))
    implies
    ((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and ((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
      I[[Prescription_Checker::myDrugRecord::code,now]] and I[[Prescription_Checker::myRx::drug_name,now]] =
      I[[Prescription_Checker::myDrugRecord::name,now]] and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))
      and (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the guard is not HARD_LIMIT_VIOLATED();  the axioms are assumed
  obtain ⟨hE, hI, -⟩ := hA
  obtain ⟨hV, hg⟩ := hP
  exact ⟨hV, fun h => h ⟨hg.1.1.1, hg.1.1.2, hg.1.2, hg.2⟩, hE, hI⟩

/-- Prescription_Checker.i: <<P>> -> <<P1>> in sequential composition for badhard

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::badhard
By: reduce succession
P [1049] << Rx_VALID()
            and (not ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))) >>
S [1137] ->
Q [1138] << HARD_LIMIT_VIOLATED() >>
``` -/
theorem «badhard.1» :
    holds (cond% << badhard_1 : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    ((((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
      I[[Prescription_Checker::myDrugRecord::code,now]] and I[[Prescription_Checker::myRx::drug_name,now]] =
      I[[Prescription_Checker::myDrugRecord::name,now]] and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))
      and (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < valNat(I[[iPCA_Properties::Drug_Library_Size,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and (not ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))))
    implies
    ((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- HARD_LIMIT_VIOLATED() is the guard
  exact fun h => hP.2 ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩

/-! ### Prescription_Checker.i::badhard.2

Prescription_Checker.i: <<P1>> S1 <<Q>> in sequential composition for badhard

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::badhard
By: reduce succession
P [1138] << HARD_LIMIT_VIOLATED() >>
S [1137] send new AadlEvent() via hard_limit_violated
Q [1060] << NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) or not Rx_VALID()
                or HARD_LIMIT_VIOLATED() or (SOFT_LIMIT_VIOLATED()
                and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false) >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::badhard.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::oksoft.1.1

Prescription_Checker.i: <<P>> S1 <<Q>> in sequential composition for oksoft.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::oksoft.1
By: reduce succession
P [1051] << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))) >>
S [1159] send new AadlEvent() via prescription_okay
Q [1158] << true >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::oksoft.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::oksoft.2.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for oksoft.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::oksoft.2
By: reduce succession
P [1051] << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))) >>
S [1166] assign vtbi.itm.value := myRx.vtbi
Q [1167] << I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::oksoft.2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::oksoft.2.2

Prescription_Checker.i: <<Q1>> S2 <<Q>> in sequential composition for oksoft.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::oksoft.2
By: reduce succession
P [1167] << I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >>
S [1168] send vtbi.itm via vtbi
Q [1163] << I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::oksoft.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::oksoft.3.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for oksoft.3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::oksoft.3
By: reduce succession
P [1051] << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))) >>
S [1175] assign square_bolus_rate.itm.value := myDrugRecord.square_bolus_rate_typical
Q [1176] << I[[square_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::oksoft.3.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::oksoft.3.2

Prescription_Checker.i: <<Q1>> S2 <<Q>> in sequential composition for oksoft.3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::oksoft.3
By: reduce succession
P [1176] << I[[square_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >>
S [1177] send square_bolus_rate.itm via square_bolus_rate
Q [1172] << I[[square_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::oksoft.3.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::oksoft.4.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for oksoft.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::oksoft.4
By: reduce succession
P [1051] << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))) >>
S [1184] assign max_drug_per_hour.itm.value := myRx.max_drug_per_hour
Q [1185] << I[[max_drug_per_hour::itm::value,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::oksoft.4.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::oksoft.4.2

Prescription_Checker.i: <<Q1>> S2 <<Q>> in sequential composition for oksoft.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::oksoft.4
By: reduce succession
P [1185] << I[[max_drug_per_hour::itm::value,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >>
S [1186] send max_drug_per_hour.itm via max_drug_per_hour
Q [1181] << I[[max_drug_per_hour::itm::value,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::oksoft.4.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::oksoft.5.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for oksoft.5

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::oksoft.5
By: reduce succession
P [1051] << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))) >>
S [1193] assign patient_bolus_rate.itm.value := myRx.patient_bolus_rate
Q [1194] << I[[patient_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]
                >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::oksoft.5.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::oksoft.5.2

Prescription_Checker.i: <<Q1>> S2 <<Q>> in sequential composition for oksoft.5

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::oksoft.5
By: reduce succession
P [1194] << I[[patient_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]
                >>
S [1195] send patient_bolus_rate.itm via patient_bolus_rate
Q [1190] << I[[patient_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]
                >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::oksoft.5.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::oksoft.6.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for oksoft.6

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::oksoft.6
By: reduce succession
P [1051] << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))) >>
S [1202] assign basal_rate.itm.value := myRx.basal_flow_rate
Q [1203] << I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]] >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::oksoft.6.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::oksoft.6.2

Prescription_Checker.i: <<Q1>> S2 <<Q>> in sequential composition for oksoft.6

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::oksoft.6
By: reduce succession
P [1203] << I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]] >>
S [1204] send basal_rate.itm via basal_rate
Q [1199] << I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]] >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::oksoft.6.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::oksoft.7.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for oksoft.7

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::oksoft.7
By: reduce succession
P [1051] << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))) >>
S [1211] assign minimum_time_between_bolus.itm.value := myRx.minimum_time_between_bolus
Q [1212] << realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::oksoft.7.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::oksoft.7.2

Prescription_Checker.i: <<Q1>> S2 <<Q>> in sequential composition for oksoft.7

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::oksoft.7
By: reduce succession
P [1212] << realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>
S [1214] send minimum_time_between_bolus.itm via minimum_time_between_bolus
Q [1208] << realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::oksoft.7.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Prescription_Checker.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in oksoft

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::oksoft
By: reduce fork
P [1051] << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
            and (I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]])
            and (I[[square_bolus_rate::itm::value,now]] =
                I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]])
            and (I[[max_drug_per_hour::itm::value,now]] =
                I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])
            and (I[[patient_bolus_rate::itm::value,now]] =
                I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]])
            and (I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]])
            and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])) >>
S [1224] ->
Q [1054] << Rx_APPROVED() >>
``` -/
theorem «oksoft.8» :
    holds (cond% << oksoft_8 : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    ((((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
      I[[Prescription_Checker::myDrugRecord::code,now]] and I[[Prescription_Checker::myRx::drug_name,now]] =
      I[[Prescription_Checker::myDrugRecord::name,now]] and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))
      and (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour_feature,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi_feature,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus_feature,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < valNat(I[[iPCA_Properties::Drug_Library_Size,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and ((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
      I[[Prescription_Checker::myDrugRecord::code,now]] and I[[Prescription_Checker::myRx::drug_name,now]] =
      I[[Prescription_Checker::myDrugRecord::name,now]] and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))
      and (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour_feature,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi_feature,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus_feature,now]]))
      and ((((realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
      and (I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]])
      and (I[[square_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]])
      and (I[[max_drug_per_hour::itm::value,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])
      and (I[[patient_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]])
      and (I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])))
    implies
    (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- Rx_APPROVED():  valid, no hard limit violated, and (the guard) no soft limit violated
  obtain ⟨⟨hV, hN, -, -⟩, hg, -⟩ := hP
  exact ⟨hV, hN, Or.inr fun h => h ⟨hg.1.1.1, hg.1.1.2, hg.1.2, hg.2⟩⟩

/-- Prescription_Checker.i: <<P>> -> <<P1>> in sequential composition for badsoft

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::badsoft
By: reduce succession
P [1051] << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and (not ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))) >>
S [1235] ->
Q [1236] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >>
``` -/
theorem «badsoft.1» :
    holds (cond% << badsoft_1 : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    ((((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
      I[[Prescription_Checker::myDrugRecord::code,now]] and I[[Prescription_Checker::myRx::drug_name,now]] =
      I[[Prescription_Checker::myDrugRecord::name,now]] and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))
      and (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < valNat(I[[iPCA_Properties::Drug_Library_Size,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and ((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
      I[[Prescription_Checker::myDrugRecord::code,now]] and I[[Prescription_Checker::myRx::drug_name,now]] =
      I[[Prescription_Checker::myDrugRecord::name,now]] and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))
      and (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (not ((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))
    implies
    ((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
      and (I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and ((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
      I[[Prescription_Checker::myDrugRecord::code,now]] and I[[Prescription_Checker::myRx::drug_name,now]] =
      I[[Prescription_Checker::myDrugRecord::name,now]] and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))
      and (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- SOFT_LIMIT_VIOLATED() is the guard
  obtain ⟨⟨hV, hN, hE, hI⟩, hng⟩ := hP
  exact ⟨fun h => hng ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩, hV, hE, hN, hI⟩

/-! ### Prescription_Checker.i::badsoft.2

Prescription_Checker.i: <<P1>> S1 <<Q>> in sequential composition for badsoft

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::badsoft
By: reduce succession
P [1236] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >>
S [1235] send new AadlEvent() via soft_limit_warning
Q [1056] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::badsoft.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::yessoft.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for yessoft

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::yessoft
By: reduce succession
P [1056] << (SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and (confirm_soft_limit_exception@now and (exists v~Item that
                  v in I[[confirm_soft_limit_exception::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(SoftLimit) ., now are
                   not ((confirm_soft_limit_exception@u and (exists v~Item that
                         v in I[[confirm_soft_limit_exception::incomingBuffer::elements,u]]))
                             or (reject_soft_limit_exception@u and (exists v~Item that
                                   v in
                                      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
                                       or (quit@u and (exists v~Item that
                                             v in I[[quit::incomingBuffer::elements,u]])))) >>
S [1248] accept AadlEvent via confirm_soft_limit_exception
Q [1249] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::yessoft.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::yessoft.2.1.1

Prescription_Checker.i: <<P>> S1 <<Q>> in sequential composition for yessoft.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::yessoft.2.1
By: reduce succession
P [1249] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >>
S [1264] send new AadlEvent() via prescription_okay
Q [1263] << true >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::yessoft.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::yessoft.2.2.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for yessoft.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::yessoft.2.2
By: reduce succession
P [1249] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >>
S [1271] assign vtbi.itm.value := myRx.vtbi
Q [1272] << I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::yessoft.2.2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::yessoft.2.2.2

Prescription_Checker.i: <<Q1>> S2 <<Q>> in sequential composition for yessoft.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::yessoft.2.2
By: reduce succession
P [1272] << I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >>
S [1273] send vtbi.itm via vtbi
Q [1268] << I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::yessoft.2.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::yessoft.2.3.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for yessoft.2.3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::yessoft.2.3
By: reduce succession
P [1249] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >>
S [1280] assign square_bolus_rate.itm.value := myDrugRecord.square_bolus_rate_typical
Q [1281] << I[[square_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::yessoft.2.3.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::yessoft.2.3.2

Prescription_Checker.i: <<Q1>> S2 <<Q>> in sequential composition for yessoft.2.3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::yessoft.2.3
By: reduce succession
P [1281] << I[[square_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >>
S [1282] send square_bolus_rate.itm via square_bolus_rate
Q [1277] << I[[square_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::yessoft.2.3.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::yessoft.2.4.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for yessoft.2.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::yessoft.2.4
By: reduce succession
P [1249] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >>
S [1289] assign max_drug_per_hour.itm.value := myRx.max_drug_per_hour
Q [1290] << I[[max_drug_per_hour::itm::value,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::yessoft.2.4.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::yessoft.2.4.2

Prescription_Checker.i: <<Q1>> S2 <<Q>> in sequential composition for yessoft.2.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::yessoft.2.4
By: reduce succession
P [1290] << I[[max_drug_per_hour::itm::value,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >>
S [1291] send max_drug_per_hour.itm via max_drug_per_hour
Q [1286] << I[[max_drug_per_hour::itm::value,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::yessoft.2.4.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::yessoft.2.5.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for yessoft.2.5

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::yessoft.2.5
By: reduce succession
P [1249] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >>
S [1298] assign patient_bolus_rate.itm.value := myRx.patient_bolus_rate
Q [1299] << I[[patient_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]
                >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::yessoft.2.5.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::yessoft.2.5.2

Prescription_Checker.i: <<Q1>> S2 <<Q>> in sequential composition for yessoft.2.5

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::yessoft.2.5
By: reduce succession
P [1299] << I[[patient_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]
                >>
S [1300] send patient_bolus_rate.itm via patient_bolus_rate
Q [1295] << I[[patient_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]
                >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::yessoft.2.5.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::yessoft.2.6.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for yessoft.2.6

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::yessoft.2.6
By: reduce succession
P [1249] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >>
S [1307] assign basal_rate.itm.value := myRx.basal_flow_rate
Q [1308] << I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]] >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::yessoft.2.6.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::yessoft.2.6.2

Prescription_Checker.i: <<Q1>> S2 <<Q>> in sequential composition for yessoft.2.6

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::yessoft.2.6
By: reduce succession
P [1308] << I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]] >>
S [1309] send basal_rate.itm via basal_rate
Q [1304] << I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]] >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::yessoft.2.6.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::yessoft.2.7.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for yessoft.2.7

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::yessoft.2.7
By: reduce succession
P [1249] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >>
S [1316] assign minimum_time_between_bolus.itm.value := myRx.minimum_time_between_bolus
Q [1317] << realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::yessoft.2.7.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::yessoft.2.7.2

Prescription_Checker.i: <<Q1>> S2 <<Q>> in sequential composition for yessoft.2.7

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::yessoft.2.7
By: reduce succession
P [1317] << realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>
S [1319] send minimum_time_between_bolus.itm via minimum_time_between_bolus
Q [1313] << realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::yessoft.2.7.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Prescription_Checker.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in yessoft.2

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::yessoft.2
By: reduce fork
P [1249] << SOFT_LIMIT_VIOLATED()
            and Rx_VALID()
            and AXIOM_Rx_EQUIV()
            and (not HARD_LIMIT_VIOLATED())
            and AXIOM_Rx_IS_INTENDED_PRESCRIPTION()
            and confirm_soft_limit_exception@now
            and (I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]])
            and (I[[square_bolus_rate::itm::value,now]] =
                I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]])
            and (I[[max_drug_per_hour::itm::value,now]] =
                I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])
            and (I[[patient_bolus_rate::itm::value,now]] =
                I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]])
            and (I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]])
            and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])) >>
S [1329] ->
Q [1054] << Rx_APPROVED() >>
``` -/
theorem «yessoft.2.8» :
    holds (cond% << yessoft_2_8 : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    ((((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
      I[[Prescription_Checker::myDrugRecord::code,now]] and I[[Prescription_Checker::myRx::drug_name,now]] =
      I[[Prescription_Checker::myDrugRecord::name,now]] and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))
      and (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour_feature,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi_feature,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus_feature,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (the_drug_record@now implies (I[[the_drug_record::itm::value::code,now]] =
      I[[iPCA_Assertions::DRUG_CODE,now]])) and (drug_not_in_library@now
      implies ((not (exists j~Nat that j < valNat(I[[iPCA_Properties::Drug_Library_Size,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))))
      and (confirm_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
      and (I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and ((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
      I[[Prescription_Checker::myDrugRecord::code,now]] and I[[Prescription_Checker::myRx::drug_name,now]] =
      I[[Prescription_Checker::myDrugRecord::name,now]] and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))
      and (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]]))))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour_feature,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi_feature,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus_feature,now]]) and confirm_soft_limit_exception@now
      and (I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]])
      and (I[[square_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]])
      and (I[[max_drug_per_hour::itm::value,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])
      and (I[[patient_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]])
      and (I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]])
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]])))
    implies
    (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]]))))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- Rx_APPROVED():  valid, no hard limit violated, and the clinician approved the soft limit
  -- (confirm_soft_limit_exception's assumption)
  obtain ⟨-, hV, -, hN, -, hc, -⟩ := hP
  exact ⟨hV, hN, Or.inl (hA.2.2.2.2.2.1 hc)⟩

/-! ### Prescription_Checker.i::nosoft.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for nosoft

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::nosoft
By: reduce succession
P [1056] << (SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and (reject_soft_limit_exception@now and (exists v~Item that
                  v in I[[reject_soft_limit_exception::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(SoftLimit) ., now are
                   not ((confirm_soft_limit_exception@u and (exists v~Item that
                         v in I[[confirm_soft_limit_exception::incomingBuffer::elements,u]]))
                             or (reject_soft_limit_exception@u and (exists v~Item that
                                   v in
                                      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
                                       or (quit@u and (exists v~Item that
                                             v in I[[quit::incomingBuffer::elements,u]])))) >>
S [1341] accept AadlEvent via reject_soft_limit_exception
Q [1342] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and reject_soft_limit_exception@now >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::nosoft.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::quit_WaitForRx.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for quit_WaitForRx

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::quit_WaitForRx
By: reduce succession
P [1349] << (quit@now and (exists v~Item that
                             v in I[[quit::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(WaitForRx) ., now are
                   not ((check_prescription@u and (exists v~Item that
                         v in I[[check_prescription::incomingBuffer::elements,u]]))
                             or (quit@u and (exists v~Item that
                                               v in I[[quit::incomingBuffer::elements,u]])))) >>
S [1354] accept AadlEvent via quit
Q [1355] << quit@now >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::quit_WaitForRx.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::quit_GettingDrugRecord.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for quit_GettingDrugRecord

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::quit_GettingDrugRecord
By: reduce succession
P [1360] << (quit@now and (exists v~Item that
                             v in I[[quit::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(GettingDrugRecord) ., now are
                   not ((the_drug_record@u and (exists v~Item that
                                                  v in
                                                  I[[the_drug_record::incomingBuffer::elements,u]]))
                                                      or
                                                      (drug_not_in_library@u and (exists v~Item that
                                                            v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                                or (quit@u and (exists v~Item that
                                                                      v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                          >>
S [1365] accept AadlEvent via quit
Q [1366] << quit@now >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::quit_GettingDrugRecord.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::quit_OutputRx.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for quit_OutputRx

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::quit_OutputRx
By: reduce succession
P [1054] << Rx_APPROVED()
            and (quit@now and (exists v~Item that
                                 v in I[[quit::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(OutputRx) ., now are
                   not (quit@u and (exists v~Item that
                                      v in I[[quit::incomingBuffer::elements,u]]))) >>
S [1376] accept AadlEvent via quit
Q [1377] << Rx_APPROVED() and quit@now >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::quit_OutputRx.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::quit_SoftLimit.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for quit_SoftLimit

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::quit_SoftLimit
By: reduce succession
P [1056] << (SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and (quit@now and (exists v~Item that
                                 v in I[[quit::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(SoftLimit) ., now are
                   not ((confirm_soft_limit_exception@u and (exists v~Item that
                         v in I[[confirm_soft_limit_exception::incomingBuffer::elements,u]]))
                             or (reject_soft_limit_exception@u and (exists v~Item that
                                   v in
                                      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
                                       or (quit@u and (exists v~Item that
                                             v in I[[quit::incomingBuffer::elements,u]])))) >>
S [1387] accept AadlEvent via quit
Q [1388] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and quit@now >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::quit_SoftLimit.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::quit_BadRx.1

Prescription_Checker.i: <<P>> S1 <<Q1>> in sequential composition for quit_BadRx

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Prescription_Checker.i::quit_BadRx
By: reduce succession
P [1060] << (NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) or not Rx_VALID()
                or HARD_LIMIT_VIOLATED() or (SOFT_LIMIT_VIOLATED()
                and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
            and (quit@now and (exists v~Item that
                                 v in I[[quit::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(BadRx) ., now are
                   not (quit@u and (exists v~Item that
                                      v in I[[quit::incomingBuffer::elements,u]]))) >>
S [1400] accept AadlEvent via quit
Q [1401] << (NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) or not Rx_VALID()
                or HARD_LIMIT_VIOLATED() or (SOFT_LIMIT_VIOLATED()
                and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
                and quit@now >>
```

Reduced in `PC_2` (its obligations derived from `Prescription_Checker.i::quit_BadRx.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end PC_1.Prescription_Checker.i
