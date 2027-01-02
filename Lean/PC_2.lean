import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# PC_2:  PC_1.po with atomic actions reduced

Generated from `PC_2.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace PC_2.Prescription_Checker.i

/-- Prescription_Checker.i: Serban's Theorem:  disjunction of execute conditions leaving state CheckRx, <<M(CheckRx)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1946] << true >>
S [1946] ->
Q [2013] << (((I[[Prescription_Checker::myRx::code,now]] =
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
    holds (cond% << CheckRx_serban : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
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
P [1948] << Rx_VALID() >>
S [1947] ->
Q [2025] << (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
            or (not (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
               realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]]))))
                >>
``` -/
theorem RxValid_serban :
    holds (cond% << RxValid_serban : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]]))
    implies
    ((((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      or (not (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))))) >>) := by
  simp only [holds, id]; intros
  -- a guard or its negation
  exact Classical.em _

/-- Prescription_Checker.i: Serban's Theorem:  disjunction of execute conditions leaving state HardLimitsMet, <<M(HardLimitsMet)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1950] << Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >>
S [1949] ->
Q [2045] << (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
            or (not (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
               realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))
                >>
``` -/
theorem HardLimitsMet_serban :
    holds (cond% << HardLimitsMet_serban : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
    implies
    ((((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
      or (not (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))) >>) := by
  simp only [holds, id]; intros
  -- a guard or its negation
  exact Classical.em _

/-- Prescription_Checker.i: <<P>> -> <<Q>> for input on port check_prescription (Accept) in getrx.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::getrx.1
By: Accept
P [1971] << (check_prescription@now and (exists v~Item that
                                           v in
                                             I[[check_prescription::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(WaitForRx) ., now are
                   not ((check_prescription@u and (exists v~Item that
                         v in I[[check_prescription::incomingBuffer::elements,u]]))
                             or (confirm_soft_limit_exception@u and (exists v~Item that
                                   v in
                                     I[[confirm_soft_limit_exception::incomingBuffer::elements,u]]))
                                       or (reject_soft_limit_exception@u and (exists v~Item that
                                             v in
                                      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
                                                 or (quit@u and (exists v~Item that
                                                       v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                           >>
S [1976] ->
Q [1977] << check_prescription@now >>
``` -/
theorem «getrx.1.1» :
    holds (cond% << getrx_1_1 : check_prescription,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception,quit,WaitForRx~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((check_prescription@now and (exists v~Item that v in I[[check_prescription::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(WaitForRx) ., now are not ((check_prescription@u
      and (exists v~Item that v in I[[check_prescription::incomingBuffer::elements,u]]))
      or (confirm_soft_limit_exception@u and (exists v~Item that v in
      I[[confirm_soft_limit_exception::incomingBuffer::elements,u]]))
      or (reject_soft_limit_exception@u and (exists v~Item that v in
      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    (check_prescription@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- a projection of the precondition
  exact hP.1.1

/-- Prescription_Checker.i: <<P>> -> <<Q[myRx := prescription.itm.value]>> for assignment (Assignment, wp) in getrx.2

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::getrx.2
By: Assignment
P [1977] << check_prescription@now >>
S [1978] ->
Q [1979] << (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]) >>
``` -/
theorem «getrx.2.1» :
    holds (cond% << getrx_2_1 : check_prescription,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((check_prescription@now)
    implies
    ((I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- the prescription read has DRUG_CODE (the prescription port's assumption)
  exact hA.2.2.1

/-- Prescription_Checker.i: <<P>> -> <<Q[get_drug_record.itm.value := myRx.code]>> for assignment (Assignment, wp) in getrx.3

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::getrx.3
By: Assignment
P [1979] << AXIOM_Rx_DRUG_CODE() >>
S [1980] ->
Q [1981] << AXIOM_Rx_DRUG_CODE() and I[[Prescription_Checker::myRx::code,now]] =
                I[[iPCA_Assertions::DRUG_CODE,now]] >>
``` -/
theorem «getrx.3.1» :
    holds (cond% << getrx_3_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((I[[Prescription_Checker::myRx::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]))
    implies
    ((I[[Prescription_Checker::myRx::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and I[[Prescription_Checker::myRx::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- get_drug_record's new value is myRx's code, DRUG_CODE (AXIOM_Rx_DRUG_CODE)
  exact ⟨hP, hP⟩

/-- Prescription_Checker.i: <<P>> -> <<R>> for input on port the_drug_record (Accept) in getdr.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::getdr.1
By: Accept
P [1988] << (the_drug_record@now and (exists v~Item that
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
S [1993] ->
Q [1994] << the_drug_record@now >>
``` -/
theorem «getdr.1.1» :
    holds (cond% << getdr_1_1 : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception,quit,GettingDrugRecord~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((the_drug_record@now and (exists v~Item that v in I[[the_drug_record::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(GettingDrugRecord) ., now are not
      ((the_drug_record@u and (exists v~Item that v in I[[the_drug_record::incomingBuffer::elements,u]]))
      or (drug_not_in_library@u and (exists v~Item that v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    (the_drug_record@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- a projection of the precondition
  exact hP.1.1

/-- Prescription_Checker.i: <<R and V(the_drug_record)>> -> <<Q>> for input on port the_drug_record (Accept) in getdr.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::getdr.1
By: Accept
P [1994] << the_drug_record@now
            and (I[[the_drug_record::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
                >>
S [1993] ->
Q [1994] << the_drug_record@now and I[[the_drug_record::itm::value::code,now]] =
                I[[iPCA_Assertions::DRUG_CODE,now]] >>
``` -/
theorem «getdr.1.2» :
    holds (cond% << getdr_1_2 : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((the_drug_record@now and (I[[the_drug_record::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]))
    implies
    (the_drug_record@now and I[[the_drug_record::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])) >>) := by
  po_tauto

/-- Prescription_Checker.i: <<P>> -> <<Q[myDrugRecord := the_drug_record.itm.value]>> for assignment (Assignment, wp) in getdr.2

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::getdr.2
By: Assignment
P [1994] << the_drug_record@now and I[[the_drug_record::itm::value::code,now]] =
                I[[iPCA_Assertions::DRUG_CODE,now]] >>
S [1996] ->
Q [1997] << (I[[the_drug_record::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]) >>
``` -/
theorem «getdr.2.1» :
    holds (cond% << getdr_2_1 : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((the_drug_record@now and I[[the_drug_record::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
    implies
    ((I[[the_drug_record::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the drug record taken has DRUG_CODE (the accept's assertion)
  exact hP.2

/-- Prescription_Checker.i: <<P>> -> <<Q>> for input on port drug_not_in_library (Accept) in dnil.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::dnil.1
By: Accept
P [2002] << (drug_not_in_library@now and (exists v~Item that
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
S [2007] ->
Q [2008] << drug_not_in_library@now >>
``` -/
theorem «dnil.1.1» :
    holds (cond% << dnil_1_1 : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception,quit,GettingDrugRecord~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((drug_not_in_library@now and (exists v~Item that v in I[[drug_not_in_library::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(GettingDrugRecord) ., now are not
      ((the_drug_record@u and (exists v~Item that v in I[[the_drug_record::incomingBuffer::elements,u]]))
      or (drug_not_in_library@u and (exists v~Item that v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    (drug_not_in_library@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- a projection of the precondition
  exact hP.1.1

/-- Prescription_Checker.i: <<Q1>> -> <<Q>> in sequential composition for dnil

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::dnil
By: reduce succession
P [2008] << drug_not_in_library@now >>
S [2009] ->
Q [1959] << NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) or not Rx_VALID()
                or HARD_LIMIT_VIOLATED() or (SOFT_LIMIT_VIOLATED()
                and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false) >>
``` -/
theorem «dnil.2» :
    holds (cond% << dnil_2 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      or ((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
      and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- no drug found (drug_not_in_library's assumption)
  exact Or.inl (hA.2.2.2.1 hP)

/-- Prescription_Checker.i: <<M(CheckRx) and x>> -> <<M(RxValid)>> for check: CheckRx-[x]->RxValid{}

`P implies Q` at every instant `now`.

```
P [2013] << ((I[[Prescription_Checker::myRx::code,now]] =
                I[[Prescription_Checker::myDrugRecord::code,now]])
                and (I[[Prescription_Checker::myRx::drug_name,now]] =
                I[[Prescription_Checker::myDrugRecord::name,now]]))
                and (I[[Prescription_Checker::myRx::concentration,now]] =
                I[[Prescription_Checker::myDrugRecord::concentration,now]]) >>
S [2013] ->
Q [1948] << Rx_VALID() >>
``` -/
theorem check :
    holds (cond% << check : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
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
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- Rx_VALID() is the guard
  exact ⟨hP.1.1, hP.1.2, hP.2⟩

/-- Prescription_Checker.i: <<M(CheckRx) and x>> -> <<M(BadRx)>> for badrx: CheckRx-[x]->BadRx{}

`P implies Q` at every instant `now`.

```
P [2019] << not (((I[[Prescription_Checker::myRx::code,now]] =
                I[[Prescription_Checker::myDrugRecord::code,now]])
                and (I[[Prescription_Checker::myRx::drug_name,now]] =
                I[[Prescription_Checker::myDrugRecord::name,now]]))
                and (I[[Prescription_Checker::myRx::concentration,now]] =
                I[[Prescription_Checker::myDrugRecord::concentration,now]])) >>
S [2019] ->
Q [1959] << NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) or not Rx_VALID()
                or HARD_LIMIT_VIOLATED() or (SOFT_LIMIT_VIOLATED()
                and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false) >>
``` -/
theorem badrx :
    holds (cond% << badrx : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      or ((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
      and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- not Rx_VALID(), the guard
  exact Or.inr (Or.inl fun h => hP ⟨⟨h.1, h.2.1⟩, h.2.2⟩)

/-- Prescription_Checker.i: <<M(RxValid) and x>> -> <<M(HardLimitsMet)>> for okhard: RxValid-[x]->HardLimitsMet{}

`P implies Q` at every instant `now`.

```
P [1948] << Rx_VALID()
            and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
                >>
S [2025] ->
Q [1950] << Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >>
``` -/
theorem okhard :
    holds (cond% << okhard : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]]))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- the guard is not HARD_LIMIT_VIOLATED();  the axioms are assumed
  obtain ⟨hE, hI, -⟩ := hA
  obtain ⟨hV, hg⟩ := hP
  exact ⟨hV, fun h => h ⟨hg.1.1.1.1, hg.1.1.1.2, hg.1.1.2, hg.1.2, hg.2⟩, hE, hI⟩

/-- Prescription_Checker.i: <<P>> -> <<P1>> in sequential composition for badhard

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::badhard
By: reduce succession
P [1948] << Rx_VALID()
            and (not (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
                and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
               realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]]))))
                >>
S [2039] ->
Q [2040] << HARD_LIMIT_VIOLATED() >>
``` -/
theorem «badhard.1» :
    holds (cond% << badhard_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((I[[Prescription_Checker::myRx::code,now]] = I[[Prescription_Checker::myDrugRecord::code,now]]
      and I[[Prescription_Checker::myRx::drug_name,now]] = I[[Prescription_Checker::myDrugRecord::name,now]]
      and I[[Prescription_Checker::myRx::concentration,now]] =
      I[[Prescription_Checker::myDrugRecord::concentration,now]])
      and (not (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])))
      and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))))
    implies
    ((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- HARD_LIMIT_VIOLATED() is the guard
  exact fun h => hP.2 ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩

/-- Prescription_Checker.i: <<P and hard_limit_violated@now and Occurs(hard_limit_violated,now)>> -> <<Q>> for output on event port hard_limit_violated (SendEventPort) in badhard.2

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::badhard.2
By: SendEventPort
P [2040] << HARD_LIMIT_VIOLATED()
            and hard_limit_violated@now
            and Occurs(hard_limit_violated,now) >>
S [2039] ->
Q [1959] << NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) or not Rx_VALID()
                or HARD_LIMIT_VIOLATED() or (SOFT_LIMIT_VIOLATED()
                and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false) >>
``` -/
theorem «badhard.2.1» :
    holds (cond% << badhard_2_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception,hard_limit_violated~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]]))) and hard_limit_violated@now
      and Occurs(hard_limit_violated,now))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      or ((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
      and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- HARD_LIMIT_VIOLATED()
  exact Or.inr (Or.inr (Or.inl hP.1))

/-- Prescription_Checker.i: <<P>> -> <<M(prescription_okay)>> for output on event port prescription_okay (SendEventPort) in oksoft.1.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::oksoft.1.1
By: SendEventPort
P [1950] << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
                >>
S [2062] ->
Q [1851] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «oksoft.1.1.1» :
    holds (cond% << oksoft_1_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- the guard is not SOFT_LIMIT_VIOLATED():  Rx_APPROVED(), so RxOKAY (AXIOM_Rx_EQUIV)
  obtain ⟨⟨hV, hN, hE, -⟩, hg⟩ := hP
  exact hE.2 ⟨hV, hN, Or.inr fun h => h ⟨hg.1.1.1.1, hg.1.1.1.2, hg.1.1.2, hg.1.2, hg.2⟩⟩

/-- Prescription_Checker.i: <<P>> -> <<Q[vtbi.itm.value := myRx.vtbi]>> for assignment (Assignment, wp) in oksoft.2.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::oksoft.2.1
By: Assignment
P [1950] << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
                >>
S [2069] ->
Q [2070] << I[[Prescription_Checker::myRx::vtbi,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >>
``` -/
theorem «oksoft.2.1.1» :
    holds (cond% << oksoft_2_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))
    implies
    (I[[Prescription_Checker::myRx::vtbi,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]])) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- vtbi's value is the intended prescription's (AXIOM_Rx_IS_INTENDED_PRESCRIPTION)
  have hI := hA.2.1
  exact (hI.2.2.2.2.1).symm

/-- Prescription_Checker.i: <<P>> -> <<V(vtbi)>> for output on data port vtbi (SendDataPort) in oksoft.2.2

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::oksoft.2.2
By: SendDataPort
P [2070] << I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >>
S [2071] ->
Q [1856] << realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) >>
``` -/
theorem «oksoft.2.2.1» :
    holds (cond% << oksoft_2_2_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi_feature,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]])
    implies
    (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- the port's value is the ghost's (its postcondition), so their reals are:  its value assertion
  show realOf _ = realOf _
  rw [show _ = _ from hP]

/-- Prescription_Checker.i: <<P>> -> <<Q[square_bolus_rate.itm.value := myDrugRecord.square_bolus_rate_typical]>> for assignment (Assignment, wp) in oksoft.3.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::oksoft.3.1
By: Assignment
P [1950] << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
                >>
S [2078] ->
Q [2079] << I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]] =
                I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >>
``` -/
theorem «oksoft.3.1.1» :
    holds (cond% << oksoft_3_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))
    implies
    (I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]] =
      I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]])) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- square_bolus_rate's value is the intended prescription's (AXIOM_Rx_IS_INTENDED_PRESCRIPTION)
  have hI := hA.2.1
  exact (hI.1).symm

/-- Prescription_Checker.i: <<P>> -> <<V(square_bolus_rate)>> for output on data port square_bolus_rate (SendDataPort) in oksoft.3.2

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::oksoft.3.2
By: SendDataPort
P [2079] << I[[square_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >>
S [2080] ->
Q [1861] << realOf(I[[square_bolus_rate::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]) >>
``` -/
theorem «oksoft.3.2.1» :
    holds (cond% << oksoft_3_2_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((I[[square_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]])
    implies
    (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- the port's value is the ghost's (its postcondition), so their reals are:  its value assertion
  show realOf _ = realOf _
  rw [show _ = _ from hP]

/-- Prescription_Checker.i: <<P>> -> <<Q[max_drug_per_hour.itm.value := myRx.max_drug_per_hour]>> for assignment (Assignment, wp) in oksoft.4.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::oksoft.4.1
By: Assignment
P [1950] << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
                >>
S [2087] ->
Q [2088] << I[[Prescription_Checker::myRx::max_drug_per_hour,now]] =
                I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >>
``` -/
theorem «oksoft.4.1.1» :
    holds (cond% << oksoft_4_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))
    implies
    (I[[Prescription_Checker::myRx::max_drug_per_hour,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- max_drug_per_hour's value is the intended prescription's (AXIOM_Rx_IS_INTENDED_PRESCRIPTION)
  have hI := hA.2.1
  exact (hI.2.2.1).symm

/-- Prescription_Checker.i: <<P>> -> <<V(max_drug_per_hour)>> for output on data port max_drug_per_hour (SendDataPort) in oksoft.4.2

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::oksoft.4.2
By: SendDataPort
P [2088] << I[[max_drug_per_hour::itm::value,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >>
S [2089] ->
Q [1882] << realOf(I[[max_drug_per_hour::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) >>
``` -/
theorem «oksoft.4.2.1» :
    holds (cond% << oksoft_4_2_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour_feature,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((I[[max_drug_per_hour::itm::value,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])
    implies
    (realOf(I[[max_drug_per_hour::itm::value,now]]) = realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- the port's value is the ghost's (its postcondition), so their reals are:  its value assertion
  show realOf _ = realOf _
  rw [show _ = _ from hP]

/-- Prescription_Checker.i: <<P>> -> <<Q[patient_bolus_rate.itm.value := myRx.patient_bolus_rate]>> for assignment (Assignment, wp) in oksoft.5.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::oksoft.5.1
By: Assignment
P [1950] << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
                >>
S [2096] ->
Q [2097] << I[[Prescription_Checker::myRx::patient_bolus_rate,now]] =
                I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] >>
``` -/
theorem «oksoft.5.1.1» :
    holds (cond% << oksoft_5_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))
    implies
    (I[[Prescription_Checker::myRx::patient_bolus_rate,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]])) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- patient_bolus_rate's value is the intended prescription's (AXIOM_Rx_IS_INTENDED_PRESCRIPTION)
  have hI := hA.2.1
  exact (hI.2.1).symm

/-- Prescription_Checker.i: <<P>> -> <<V(patient_bolus_rate)>> for output on data port patient_bolus_rate (SendDataPort) in oksoft.5.2

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::oksoft.5.2
By: SendDataPort
P [2097] << I[[patient_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]
                >>
S [2098] ->
Q [1866] << realOf(I[[patient_bolus_rate::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) >>
``` -/
theorem «oksoft.5.2.1» :
    holds (cond% << oksoft_5_2_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((I[[patient_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]])
    implies
    (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- the port's value is the ghost's (its postcondition), so their reals are:  its value assertion
  show realOf _ = realOf _
  rw [show _ = _ from hP]

/-- Prescription_Checker.i: <<P>> -> <<Q[basal_rate.itm.value := myRx.basal_flow_rate]>> for assignment (Assignment, wp) in oksoft.6.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::oksoft.6.1
By: Assignment
P [1950] << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
                >>
S [2105] ->
Q [2106] << I[[Prescription_Checker::myRx::basal_flow_rate,now]] =
                I[[iPCA_Assertions::BASAL_RATE,now]] >>
``` -/
theorem «oksoft.6.1.1» :
    holds (cond% << oksoft_6_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))
    implies
    (I[[Prescription_Checker::myRx::basal_flow_rate,now]] = I[[iPCA_Assertions::BASAL_RATE,now]])) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- basal_rate's value is the intended prescription's (AXIOM_Rx_IS_INTENDED_PRESCRIPTION)
  have hI := hA.2.1
  exact (hI.2.2.2.1).symm

/-- Prescription_Checker.i: <<P>> -> <<V(basal_rate)>> for output on data port basal_rate (SendDataPort) in oksoft.6.2

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::oksoft.6.2
By: SendDataPort
P [2106] << I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]] >>
S [2107] ->
Q [1871] << realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
                >>
``` -/
theorem «oksoft.6.2.1» :
    holds (cond% << oksoft_6_2_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]])
    implies
    (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- the port's value is the ghost's (its postcondition), so their reals are:  its value assertion
  show realOf _ = realOf _
  rw [show _ = _ from hP]

/-- Prescription_Checker.i: <<P>> -> <<Q[minimum_time_between_bolus.itm.value := myRx.minimum_time_between_bolus]>> for assignment (Assignment, wp) in oksoft.7.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::oksoft.7.1
By: Assignment
P [1950] << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
                >>
S [2114] ->
Q [2115] << realOf(I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]) =
                realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>
``` -/
theorem «oksoft.7.1.1» :
    holds (cond% << oksoft_7_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))
    implies
    (realOf(I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- minimum_time_between_bolus's value is the intended prescription's
  -- (AXIOM_Rx_IS_INTENDED_PRESCRIPTION, its last conjunct)
  have hI := hA.2.1
  show realOf _ = realOf _
  rw [show _ = _ from hI.2.2.2.2.2]

/-- Prescription_Checker.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in oksoft

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::oksoft
By: reduce fork
P [1950] << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
S [2127] ->
Q [1953] << Rx_APPROVED() >>
``` -/
theorem «oksoft.8» :
    holds (cond% << oksoft_8 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour_feature,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi_feature,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus_feature,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour_feature,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi_feature,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus_feature,now]]))
      and (((((realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- Rx_APPROVED():  valid, no hard limit violated, and (the guard) no soft limit violated
  obtain ⟨⟨hV, hN, -, -⟩, hg, -⟩ := hP
  exact ⟨hV, hN, Or.inr fun h => h ⟨hg.1.1.1.1, hg.1.1.1.2, hg.1.1.2, hg.1.2, hg.2⟩⟩

/-- Prescription_Checker.i: <<P>> -> <<P1>> in sequential composition for badsoft

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::badsoft
By: reduce succession
P [1950] << (Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and (not (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
                and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
                realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
                and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
               realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))
                >>
S [2139] ->
Q [2140] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >>
``` -/
theorem «badsoft.1» :
    holds (cond% << badsoft_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (not (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]]))
      and (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])))
      and (realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
    implies
    ((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- SOFT_LIMIT_VIOLATED() is the guard
  obtain ⟨⟨hV, hN, hE, hI⟩, hng⟩ := hP
  exact ⟨fun h => hng ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩, hV, hE, hN, hI⟩

/-- Prescription_Checker.i: <<P>> -> <<M(soft_limit_warning)>> for output on event port soft_limit_warning (SendEventPort) in badsoft.2

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::badsoft.2
By: SendEventPort
P [2140] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >>
S [2139] ->
Q [1920] << SOFT_LIMIT_VIOLATED() >>
``` -/
theorem «badsoft.2.1» :
    holds (cond% << badsoft_2_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
    implies
    ((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- a projection of the precondition
  exact hP.1

/-- Prescription_Checker.i: <<P and soft_limit_warning@now and Occurs(soft_limit_warning,now)>> -> <<Q>> for output on event port soft_limit_warning (SendEventPort) in badsoft.2

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::badsoft.2
By: SendEventPort
P [2140] << (SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and soft_limit_warning@now
            and Occurs(soft_limit_warning,now) >>
S [2139] ->
Q [1955] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >>
``` -/
theorem «badsoft.2.2» :
    holds (cond% << badsoft_2_2 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception,soft_limit_warning~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]])) and soft_limit_warning@now
      and Occurs(soft_limit_warning,now))
    implies
    ((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- a projection of the precondition
  exact hP.1

/-- Prescription_Checker.i: <<P>> -> <<Q>> for input on port confirm_soft_limit_exception (Accept) in yessoft.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::yessoft.1
By: Accept
P [1955] << (SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and (confirm_soft_limit_exception@now and (exists v~Item that
                  v in I[[confirm_soft_limit_exception::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(SoftLimit) ., now are
                   not ((confirm_soft_limit_exception@u and (exists v~Item that
                         v in I[[confirm_soft_limit_exception::incomingBuffer::elements,u]]))
                             or (reject_soft_limit_exception@u and (exists v~Item that
                                   v in
                                      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
                                       or (long_pause@u and (exists v~Item that
                                             v in I[[long_pause::incomingBuffer::elements,u]]))
                                                 or (quit@u and (exists v~Item that
                                                       v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                           >>
S [2152] ->
Q [2153] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >>
``` -/
theorem «yessoft.1.1» :
    holds (cond% << yessoft_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception,long_pause,quit,SoftLimit~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (confirm_soft_limit_exception@now and (exists v~Item that v in
      I[[confirm_soft_limit_exception::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(SoftLimit) ., now are not ((confirm_soft_limit_exception@u
      and (exists v~Item that v in I[[confirm_soft_limit_exception::incomingBuffer::elements,u]]))
      or (reject_soft_limit_exception@u and (exists v~Item that v in
      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
      or (long_pause@u and (exists v~Item that v in I[[long_pause::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    ((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]) and confirm_soft_limit_exception@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- a projection of the precondition
  obtain ⟨⟨hS, hV, hE, hN, hI⟩, ⟨hc, -⟩, -⟩ := hP
  exact ⟨hS, hV, hE, hN, hI, hc⟩

/-- Prescription_Checker.i: <<P>> -> <<M(prescription_okay)>> for output on event port prescription_okay (SendEventPort) in yessoft.2.1.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::yessoft.2.1.1
By: SendEventPort
P [2153] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >>
S [2168] ->
Q [1851] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «yessoft.2.1.1.1» :
    holds (cond% << yessoft_2_1_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]) and confirm_soft_limit_exception@now)
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- a confirmed soft limit:  Rx_APPROVED(), so RxOKAY (AXIOM_Rx_EQUIV)
  obtain ⟨-, hV, hE, hN, -, hc⟩ := hP
  exact hE.2 ⟨hV, hN, Or.inl (hA.2.2.2.2.1 hc)⟩

/-- Prescription_Checker.i: <<P>> -> <<Q[vtbi.itm.value := myRx.vtbi]>> for assignment (Assignment, wp) in yessoft.2.2.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::yessoft.2.2.1
By: Assignment
P [2153] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >>
S [2175] ->
Q [2176] << I[[Prescription_Checker::myRx::vtbi,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >>
``` -/
theorem «yessoft.2.2.1.1» :
    holds (cond% << yessoft_2_2_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]) and confirm_soft_limit_exception@now)
    implies
    (I[[Prescription_Checker::myRx::vtbi,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]])) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- vtbi's value is the intended prescription's (AXIOM_Rx_IS_INTENDED_PRESCRIPTION)
  have hI := hA.2.1
  exact (hI.2.2.2.2.1).symm

/-- Prescription_Checker.i: <<P>> -> <<V(vtbi)>> for output on data port vtbi (SendDataPort) in yessoft.2.2.2

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::yessoft.2.2.2
By: SendDataPort
P [2176] << I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >>
S [2177] ->
Q [1856] << realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) >>
``` -/
theorem «yessoft.2.2.2.1» :
    holds (cond% << yessoft_2_2_2_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi_feature,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]])
    implies
    (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- the port's value is the ghost's (its postcondition), so their reals are:  its value assertion
  show realOf _ = realOf _
  rw [show _ = _ from hP]

/-- Prescription_Checker.i: <<P>> -> <<Q[square_bolus_rate.itm.value := myDrugRecord.square_bolus_rate_typical]>> for assignment (Assignment, wp) in yessoft.2.3.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::yessoft.2.3.1
By: Assignment
P [2153] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >>
S [2184] ->
Q [2185] << I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]] =
                I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >>
``` -/
theorem «yessoft.2.3.1.1» :
    holds (cond% << yessoft_2_3_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]) and confirm_soft_limit_exception@now)
    implies
    (I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]] =
      I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]])) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- square_bolus_rate's value is the intended prescription's (AXIOM_Rx_IS_INTENDED_PRESCRIPTION)
  have hI := hA.2.1
  exact (hI.1).symm

/-- Prescription_Checker.i: <<P>> -> <<V(square_bolus_rate)>> for output on data port square_bolus_rate (SendDataPort) in yessoft.2.3.2

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::yessoft.2.3.2
By: SendDataPort
P [2185] << I[[square_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >>
S [2186] ->
Q [1861] << realOf(I[[square_bolus_rate::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]) >>
``` -/
theorem «yessoft.2.3.2.1» :
    holds (cond% << yessoft_2_3_2_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((I[[square_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]])
    implies
    (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- the port's value is the ghost's (its postcondition), so their reals are:  its value assertion
  show realOf _ = realOf _
  rw [show _ = _ from hP]

/-- Prescription_Checker.i: <<P>> -> <<Q[max_drug_per_hour.itm.value := myRx.max_drug_per_hour]>> for assignment (Assignment, wp) in yessoft.2.4.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::yessoft.2.4.1
By: Assignment
P [2153] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >>
S [2193] ->
Q [2194] << I[[Prescription_Checker::myRx::max_drug_per_hour,now]] =
                I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >>
``` -/
theorem «yessoft.2.4.1.1» :
    holds (cond% << yessoft_2_4_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]) and confirm_soft_limit_exception@now)
    implies
    (I[[Prescription_Checker::myRx::max_drug_per_hour,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- max_drug_per_hour's value is the intended prescription's (AXIOM_Rx_IS_INTENDED_PRESCRIPTION)
  have hI := hA.2.1
  exact (hI.2.2.1).symm

/-- Prescription_Checker.i: <<P>> -> <<V(max_drug_per_hour)>> for output on data port max_drug_per_hour (SendDataPort) in yessoft.2.4.2

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::yessoft.2.4.2
By: SendDataPort
P [2194] << I[[max_drug_per_hour::itm::value,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >>
S [2195] ->
Q [1882] << realOf(I[[max_drug_per_hour::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) >>
``` -/
theorem «yessoft.2.4.2.1» :
    holds (cond% << yessoft_2_4_2_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour_feature,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((I[[max_drug_per_hour::itm::value,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])
    implies
    (realOf(I[[max_drug_per_hour::itm::value,now]]) = realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- the port's value is the ghost's (its postcondition), so their reals are:  its value assertion
  show realOf _ = realOf _
  rw [show _ = _ from hP]

/-- Prescription_Checker.i: <<P>> -> <<Q[patient_bolus_rate.itm.value := myRx.patient_bolus_rate]>> for assignment (Assignment, wp) in yessoft.2.5.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::yessoft.2.5.1
By: Assignment
P [2153] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >>
S [2202] ->
Q [2203] << I[[Prescription_Checker::myRx::patient_bolus_rate,now]] =
                I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] >>
``` -/
theorem «yessoft.2.5.1.1» :
    holds (cond% << yessoft_2_5_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]) and confirm_soft_limit_exception@now)
    implies
    (I[[Prescription_Checker::myRx::patient_bolus_rate,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]])) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- patient_bolus_rate's value is the intended prescription's (AXIOM_Rx_IS_INTENDED_PRESCRIPTION)
  have hI := hA.2.1
  exact (hI.2.1).symm

/-- Prescription_Checker.i: <<P>> -> <<V(patient_bolus_rate)>> for output on data port patient_bolus_rate (SendDataPort) in yessoft.2.5.2

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::yessoft.2.5.2
By: SendDataPort
P [2203] << I[[patient_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]
                >>
S [2204] ->
Q [1866] << realOf(I[[patient_bolus_rate::itm::value,now]]) =
                realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) >>
``` -/
theorem «yessoft.2.5.2.1» :
    holds (cond% << yessoft_2_5_2_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((I[[patient_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]])
    implies
    (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- the port's value is the ghost's (its postcondition), so their reals are:  its value assertion
  show realOf _ = realOf _
  rw [show _ = _ from hP]

/-- Prescription_Checker.i: <<P>> -> <<Q[basal_rate.itm.value := myRx.basal_flow_rate]>> for assignment (Assignment, wp) in yessoft.2.6.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::yessoft.2.6.1
By: Assignment
P [2153] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >>
S [2211] ->
Q [2212] << I[[Prescription_Checker::myRx::basal_flow_rate,now]] =
                I[[iPCA_Assertions::BASAL_RATE,now]] >>
``` -/
theorem «yessoft.2.6.1.1» :
    holds (cond% << yessoft_2_6_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]) and confirm_soft_limit_exception@now)
    implies
    (I[[Prescription_Checker::myRx::basal_flow_rate,now]] = I[[iPCA_Assertions::BASAL_RATE,now]])) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- basal_rate's value is the intended prescription's (AXIOM_Rx_IS_INTENDED_PRESCRIPTION)
  have hI := hA.2.1
  exact (hI.2.2.2.1).symm

/-- Prescription_Checker.i: <<P>> -> <<V(basal_rate)>> for output on data port basal_rate (SendDataPort) in yessoft.2.6.2

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::yessoft.2.6.2
By: SendDataPort
P [2212] << I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]] >>
S [2213] ->
Q [1871] << realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
                >>
``` -/
theorem «yessoft.2.6.2.1» :
    holds (cond% << yessoft_2_6_2_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]])
    implies
    (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- the port's value is the ghost's (its postcondition), so their reals are:  its value assertion
  show realOf _ = realOf _
  rw [show _ = _ from hP]

/-- Prescription_Checker.i: <<P>> -> <<Q[minimum_time_between_bolus.itm.value := myRx.minimum_time_between_bolus]>> for assignment (Assignment, wp) in yessoft.2.7.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::yessoft.2.7.1
By: Assignment
P [2153] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >>
S [2220] ->
Q [2221] << realOf(I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]) =
                realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>
``` -/
theorem «yessoft.2.7.1.1» :
    holds (cond% << yessoft_2_7_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]) and confirm_soft_limit_exception@now)
    implies
    (realOf(I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- minimum_time_between_bolus's value is the intended prescription's
  -- (AXIOM_Rx_IS_INTENDED_PRESCRIPTION, its last conjunct)
  have hI := hA.2.1
  show realOf _ = realOf _
  rw [show _ = _ from hI.2.2.2.2.2]

/-- Prescription_Checker.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in yessoft.2

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::yessoft.2
By: reduce fork
P [2153] << SOFT_LIMIT_VIOLATED()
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
S [2233] ->
Q [1953] << Rx_APPROVED() >>
``` -/
theorem «yessoft.2.8» :
    holds (cond% << yessoft_2_8 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour_feature,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi_feature,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus_feature,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and (not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]]))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate_feature,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- Rx_APPROVED():  valid, no hard limit violated, and the clinician approved the soft limit
  -- (confirm_soft_limit_exception's assumption)
  obtain ⟨-, hV, -, hN, -, hc, -⟩ := hP
  exact ⟨hV, hN, Or.inl (hA.2.2.2.2.1 hc)⟩

/-- Prescription_Checker.i: <<P>> -> <<Q>> for input on port reject_soft_limit_exception (Accept) in nosoft.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::nosoft.1
By: Accept
P [1955] << (SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and (reject_soft_limit_exception@now and (exists v~Item that
                  v in I[[reject_soft_limit_exception::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(SoftLimit) ., now are
                   not ((confirm_soft_limit_exception@u and (exists v~Item that
                         v in I[[confirm_soft_limit_exception::incomingBuffer::elements,u]]))
                             or (reject_soft_limit_exception@u and (exists v~Item that
                                   v in
                                      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
                                       or (long_pause@u and (exists v~Item that
                                             v in I[[long_pause::incomingBuffer::elements,u]]))
                                                 or (quit@u and (exists v~Item that
                                                       v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                           >>
S [2245] ->
Q [2246] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and reject_soft_limit_exception@now >>
``` -/
theorem «nosoft.1.1» :
    holds (cond% << nosoft_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception,long_pause,quit,SoftLimit~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (reject_soft_limit_exception@now and (exists v~Item that v in
      I[[reject_soft_limit_exception::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(SoftLimit) ., now are not ((confirm_soft_limit_exception@u
      and (exists v~Item that v in I[[confirm_soft_limit_exception::incomingBuffer::elements,u]]))
      or (reject_soft_limit_exception@u and (exists v~Item that v in
      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
      or (long_pause@u and (exists v~Item that v in I[[long_pause::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    ((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]) and reject_soft_limit_exception@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- a projection of the precondition
  obtain ⟨⟨hS, hV, hE, hN, hI⟩, ⟨hr, -⟩, -⟩ := hP
  exact ⟨hS, hV, hE, hN, hI, hr⟩

/-- Prescription_Checker.i: <<P>> -> <<Q>> for input on port quit (Accept) in quit_WaitForRx.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::quit_WaitForRx.1
By: Accept
P [2283] << (quit@now and (exists v~Item that
                             v in I[[quit::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(WaitForRx) ., now are
                   not ((check_prescription@u and (exists v~Item that
                         v in I[[check_prescription::incomingBuffer::elements,u]]))
                             or (confirm_soft_limit_exception@u and (exists v~Item that
                                   v in
                                     I[[confirm_soft_limit_exception::incomingBuffer::elements,u]]))
                                       or (reject_soft_limit_exception@u and (exists v~Item that
                                             v in
                                      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
                                                 or (quit@u and (exists v~Item that
                                                       v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                           >>
S [2288] ->
Q [2289] << quit@now >>
``` -/
theorem «quit_WaitForRx.1.1» :
    holds (cond% << quit_WaitForRx_1_1 : check_prescription,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception,quit,WaitForRx~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((quit@now and (exists v~Item that v in I[[quit::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(WaitForRx) ., now are not ((check_prescription@u
      and (exists v~Item that v in I[[check_prescription::incomingBuffer::elements,u]]))
      or (confirm_soft_limit_exception@u and (exists v~Item that v in
      I[[confirm_soft_limit_exception::incomingBuffer::elements,u]]))
      or (reject_soft_limit_exception@u and (exists v~Item that v in
      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    (quit@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- a projection of the precondition
  exact hP.1.1

/-- Prescription_Checker.i: <<P>> -> <<Q>> for input on port quit (Accept) in quit_GettingDrugRecord.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::quit_GettingDrugRecord.1
By: Accept
P [2294] << (quit@now and (exists v~Item that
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
S [2299] ->
Q [2300] << quit@now >>
``` -/
theorem «quit_GettingDrugRecord.1.1» :
    holds (cond% << quit_GettingDrugRecord_1_1 : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception,quit,GettingDrugRecord~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    (((quit@now and (exists v~Item that v in I[[quit::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(GettingDrugRecord) ., now are not
      ((the_drug_record@u and (exists v~Item that v in I[[the_drug_record::incomingBuffer::elements,u]]))
      or (drug_not_in_library@u and (exists v~Item that v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    (quit@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- a projection of the precondition
  exact hP.1.1

/-- Prescription_Checker.i: <<P>> -> <<Q>> for input on port quit (Accept) in quit_OutputRx.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::quit_OutputRx.1
By: Accept
P [1953] << Rx_APPROVED()
            and (quit@now and (exists v~Item that
                                 v in I[[quit::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(OutputRx) ., now are
                   not (quit@u and (exists v~Item that
                                      v in I[[quit::incomingBuffer::elements,u]]))) >>
S [2310] ->
Q [2311] << Rx_APPROVED() and quit@now >>
``` -/
theorem «quit_OutputRx.1.1» :
    holds (cond% << quit_OutputRx_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception,quit,OutputRx~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      and (quit@now and (exists v~Item that v in I[[quit::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(OutputRx) ., now are not (quit@u
      and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]]))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))) and quit@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- a projection of the precondition
  exact ⟨hP.1, hP.2.1.1⟩

/-- Prescription_Checker.i: <<P>> -> <<Q>> for input on port quit (Accept) in quit_SoftLimit.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::quit_SoftLimit.1
By: Accept
P [1955] << (SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and (quit@now and (exists v~Item that
                                 v in I[[quit::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(SoftLimit) ., now are
                   not ((confirm_soft_limit_exception@u and (exists v~Item that
                         v in I[[confirm_soft_limit_exception::incomingBuffer::elements,u]]))
                             or (reject_soft_limit_exception@u and (exists v~Item that
                                   v in
                                      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
                                       or (long_pause@u and (exists v~Item that
                                             v in I[[long_pause::incomingBuffer::elements,u]]))
                                                 or (quit@u and (exists v~Item that
                                                       v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                           >>
S [2321] ->
Q [2322] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and quit@now >>
``` -/
theorem «quit_SoftLimit.1.1» :
    holds (cond% << quit_SoftLimit_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception,long_pause,quit,SoftLimit~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (quit@now and (exists v~Item that v in I[[quit::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(SoftLimit) ., now are not ((confirm_soft_limit_exception@u
      and (exists v~Item that v in I[[confirm_soft_limit_exception::incomingBuffer::elements,u]]))
      or (reject_soft_limit_exception@u and (exists v~Item that v in
      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
      or (long_pause@u and (exists v~Item that v in I[[long_pause::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    ((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true)) and not
      (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]) and quit@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- a projection of the precondition
  obtain ⟨⟨hS, hV, hE, hN, hI⟩, ⟨hq, -⟩, -⟩ := hP
  exact ⟨hS, hV, hE, hN, hI, hq⟩

/-- Prescription_Checker.i: <<P>> -> <<Q>> for input on port quit (Accept) in quit_BadRx.1

`P implies Q` at every instant `now`.

```
From: Prescription_Checker.i::quit_BadRx.1
By: Accept
P [1959] << (NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) or not Rx_VALID()
                or HARD_LIMIT_VIOLATED() or (SOFT_LIMIT_VIOLATED()
                and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
            and (quit@now and (exists v~Item that
                                 v in I[[quit::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(BadRx) ., now are
                   not (quit@u and (exists v~Item that
                                      v in I[[quit::incomingBuffer::elements,u]]))) >>
S [2334] ->
Q [2335] << (NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) or not Rx_VALID()
                or HARD_LIMIT_VIOLATED() or (SOFT_LIMIT_VIOLATED()
                and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
                and quit@now >>
``` -/
theorem «quit_BadRx.1.1» :
    holds (cond% << quit_BadRx_1_1 : drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception,quit,BadRx~Occurrence :
    (((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      implies I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true)
      and (((I[[iPCA_Assertions::RxOKAY,now]] = true implies ((I[[Prescription_Checker::myRx::code,now]] =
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]]))))))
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      and (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true
      or not (not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))))
      implies I[[iPCA_Assertions::RxOKAY,now]] = true))) and ((I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] =
      I[[Prescription_Checker::myDrugRecord::square_bolus_rate_typical,now]]
      and I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] = I[[Prescription_Checker::myRx::patient_bolus_rate,now]]
      and I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] = I[[Prescription_Checker::myRx::max_drug_per_hour,now]]
      and I[[iPCA_Assertions::BASAL_RATE,now]] = I[[Prescription_Checker::myRx::basal_flow_rate,now]]
      and I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] = I[[Prescription_Checker::myRx::vtbi,now]]
      and I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Prescription_Checker::myRx::minimum_time_between_bolus,now]]))
      and (I[[prescription::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
      and (drug_not_in_library@now implies ((not (exists j~Nat that j <
      valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j +
      1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) and (confirm_soft_limit_exception@now
      implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = true))
      and (reject_soft_limit_exception@now implies (I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (I[[prescription::itm::value,now]] = I[[iPCA_Assertions::PATIENT_PRESCRIPTION,now]]))
    implies
    ((((not (exists j~Nat that j < valNat(I[[iPCA_Properties::Drug_Library_Size,now]])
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      or ((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
      and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
      and (quit@now and (exists v~Item that v in I[[quit::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(BadRx) ., now are not (quit@u
      and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]]))))
    implies
    (((not (exists j~Nat that j < valNat(I[[iPCA_Properties::Drug_Library_Size,now]])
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
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_hard,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_hard,now]])))
      or ((not (realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::vtbi,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::vtbi_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) >=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_lower_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::basal_flow_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::basal_rate_upper_soft,now]])
      and realOf(I[[Prescription_Checker::myRx::patient_bolus_rate,now]]) <=
      realOf(I[[Prescription_Checker::myDrugRecord::patient_bolus_rate_upper_soft,now]])))
      and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false)) and quit@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- a projection of the precondition
  exact ⟨hP.1, hP.2.1.1⟩

end PC_2.Prescription_Checker.i
