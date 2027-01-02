import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# PC_0:  verification conditions of ../iPCA_Operation_Threads.sysml, ../BLESS_Types.sysml, ../Physical_Types.sysml, ../Platform/Abstract_Devices.sysml, ../Platform/Buses.sysml, ../Platform/CPAL.sysml, ../Platform/Communications.sysml, ../Platform/Device_Drivers.sysml, ../Platform/Feature_Groups.sysml, ../Platform/Functional.sysml, ../Platform/Hardware.sysml, ../Platform/Human_Machine_Interface.sysml, ../Platform/Logging.sysml, ../Platform/Operation.sysml, ../Platform/Peripherals.sysml, ../Platform/Platform.sysml, ../Platform/Platform_Properties.sysml, ../Platform/Safety.sysml, ../Platform/Security.sysml, ../Platform/Separation.sysml, ../Platform/Services.sysml, ../Platform/Storage_Services.sysml, ../iPCA_Assertions.sysml, ../iPCA_Boss.sysml, ../iPCA_Buses.sysml, ../iPCA_Communication.sysml, ../iPCA_Context.sysml, ../iPCA_Control_Panel.sysml, ../iPCA_Drug_Library.sysml, ../iPCA_Feature_Groups.sysml, ../iPCA_HMI.sysml, ../iPCA_Hardware.sysml, ../iPCA_Hazard_Sets.sysml, ../iPCA_Medical_Device.sysml, ../iPCA_Operation.sysml, ../iPCA_Peripherals.sysml, ../iPCA_Power.sysml, ../iPCA_Properties.sysml, ../iPCA_Safety.sysml, ../iPCA_Security.sysml, ../iPCA_Services.sysml, ../iPCA_Types.sysml

Generated from `PC_0.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace PC_0.Prescription_Checker.i

/-- Prescription_Checker.i: Serban's Theorem:  disjunction of execute conditions leaving state CheckRx, <<M(CheckRx)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1946] << true >>
S [1946] ->
Q [2012] << (((I[[Prescription_Checker::myRx::code,now]] =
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
P [1948] << Rx_VALID() >>
S [1947] ->
Q [2024] << (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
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
    holds (cond% << RxValid_serban : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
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
Q [2044] << (((((realOf(I[[Prescription_Checker::myRx::vtbi,now]]) >=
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
    holds (cond% << HardLimitsMet_serban : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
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

/-! ### Prescription_Checker.i::getrx

Prescription_Checker.i: <<M(WaitForRx) and x>> A <<M(GettingDrugRecord)>> for getrx: WaitForRx-[x]->GettingDrugRecord{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1975] first start;
         then accept AadlEvent via check_prescription {
           @Assert{k=AssertKind::post; f="<< check_prescription@now >>";} }
         then assign myRx := prescription.itm.value {
           @Assert{k=AssertKind::post; f="<< AXIOM_Rx_DRUG_CODE() >>";} }
         then assign get_drug_record.itm.value := myRx.code {
           @Assert{k=AssertKind::post; f="<< AXIOM_Rx_DRUG_CODE() and "+
             "I[[get_drug_record::itm::value,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >>";} }
         then send get_drug_record.itm via get_drug_record;
         then done;
Q [1945] << true >>
```

Reduced in `PC_1` (its obligations derived from `Prescription_Checker.i::getrx`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::getdr

Prescription_Checker.i: <<M(GettingDrugRecord) and x>> A <<M(CheckRx)>> for getdr: GettingDrugRecord-[x]->CheckRx{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1992] first start;
         then accept AadlEvent via the_drug_record {
           @Assert{k=AssertKind::post; f="<< the_drug_record@now >>";} }
         then assign myDrugRecord := the_drug_record.itm.value {
           @Assert{k=AssertKind::post; f="<< DRUG_RECORD_HAS_CODE() >>";} }
         then done;
Q [1946] << true >>
```

Reduced in `PC_1` (its obligations derived from `Prescription_Checker.i::getdr`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::dnil

Prescription_Checker.i: <<M(GettingDrugRecord) and x>> A <<M(BadRx)>> for dnil: GettingDrugRecord-[x]->BadRx{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2001] << (drug_not_in_library@now and (exists v~Item that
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
S [2005] first start;
         then accept AadlEvent via drug_not_in_library {
           @Assert{k=AssertKind::post; f="<< drug_not_in_library@now >>";} }
         then done;
Q [1959] << NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) or not Rx_VALID()
                or HARD_LIMIT_VIOLATED() or (SOFT_LIMIT_VIOLATED()
                and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false) >>
```

Reduced in `PC_1` (its obligations derived from `Prescription_Checker.i::dnil`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Prescription_Checker.i: <<M(CheckRx) and x>> -> <<M(RxValid)>> for check: CheckRx-[x]->RxValid{}

`P implies Q` at every instant `now`.

```
P [2012] << ((I[[Prescription_Checker::myRx::code,now]] =
                I[[Prescription_Checker::myDrugRecord::code,now]])
                and (I[[Prescription_Checker::myRx::drug_name,now]] =
                I[[Prescription_Checker::myDrugRecord::name,now]]))
                and (I[[Prescription_Checker::myRx::concentration,now]] =
                I[[Prescription_Checker::myDrugRecord::concentration,now]]) >>
S [2012] ->
Q [1948] << Rx_VALID() >>
``` -/
theorem check :
    holds (cond% << check : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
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
  replace hA := hA.2  -- past what HARD_LIMIT_VIOLATED is
  -- Rx_VALID() is the guard
  exact ⟨hP.1.1, hP.1.2, hP.2⟩

/-- Prescription_Checker.i: <<M(CheckRx) and x>> -> <<M(BadRx)>> for badrx: CheckRx-[x]->BadRx{}

`P implies Q` at every instant `now`.

```
P [2018] << not (((I[[Prescription_Checker::myRx::code,now]] =
                I[[Prescription_Checker::myDrugRecord::code,now]])
                and (I[[Prescription_Checker::myRx::drug_name,now]] =
                I[[Prescription_Checker::myDrugRecord::name,now]]))
                and (I[[Prescription_Checker::myRx::concentration,now]] =
                I[[Prescription_Checker::myDrugRecord::concentration,now]])) >>
S [2018] ->
Q [1959] << NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) or not Rx_VALID()
                or HARD_LIMIT_VIOLATED() or (SOFT_LIMIT_VIOLATED()
                and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false) >>
``` -/
theorem badrx :
    holds (cond% << badrx : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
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
S [2024] ->
Q [1950] << Rx_VALID() and not HARD_LIMIT_VIOLATED() and AXIOM_Rx_EQUIV()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >>
``` -/
theorem okhard :
    holds (cond% << okhard : the_drug_record,drug_not_in_library,confirm_soft_limit_exception,reject_soft_limit_exception~Occurrence :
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

/-! ### Prescription_Checker.i::badhard

Prescription_Checker.i: <<M(RxValid) and x>> A <<M(BadRx)>> for badhard: RxValid-[x]->BadRx{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [2037] first start;
         then send new AadlEvent() via hard_limit_violated {
           @Assert{k=AssertKind::pre; f="<< HARD_LIMIT_VIOLATED() >>";} }
         then done;
Q [1959] << NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) or not Rx_VALID()
                or HARD_LIMIT_VIOLATED() or (SOFT_LIMIT_VIOLATED()
                and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false) >>
```

Reduced in `PC_1` (its obligations derived from `Prescription_Checker.i::badhard`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::oksoft

Prescription_Checker.i: <<M(HardLimitsMet) and x>> A <<M(OutputRx)>> for oksoft: HardLimitsMet-[x]->OutputRx{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [2049] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then fork concurrently;
                   then okay;
                   then vtbi_out;
                   then square_bolus_rate_out;
                   then max_drug_per_hour_out;
                   then patient_bolus_rate_out;
                   then basal_rate_out;
                   then minimum_time_between_bolus_out;
                 action okay {
                   first start;
                   then send new AadlEvent() via prescription_okay;
                   then done;
                 }
                 action vtbi_out {
                   @Assert{k=AssertKind::post; f="<< I[[vtbi::itm::value,now]] = "+
                     "I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >>";}
                   first start;
                   then assign vtbi.itm.value := myRx.vtbi {
                     @Assert{k=AssertKind::post; f="<< I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >>";} }
                   then send vtbi.itm via vtbi;
                   then done;
                 }
                 action square_bolus_rate_out {
                   @Assert{k=AssertKind::post; f="<< I[[square_bolus_rate::itm::value,now]] = "+
                     "I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >>";}
                   first start;
                   then assign square_bolus_rate.itm.value := myDrugRecord.square_bolus_rate_typical {
                     @Assert{k=AssertKind::post; f="<< I[[square_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >>";} }
                   then send square_bolus_rate.itm via square_bolus_rate;
                   then done;
                 }
                 action max_drug_per_hour_out {
                   @Assert{k=AssertKind::post; f="<< I[[max_drug_per_hour::itm::value,now]] = "+
                     "I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >>";}
                   first start;
                   then assign max_drug_per_hour.itm.value := myRx.max_drug_per_hour {
                     @Assert{k=AssertKind::post; f="<< I[[max_drug_per_hour::itm::value,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >>";} }
                   then send max_drug_per_hour.itm via max_drug_per_hour;
                   then done;
                 }
                 action patient_bolus_rate_out {
                   @Assert{k=AssertKind::post; f="<< I[[patient_bolus_rate::itm::value,now]] = "+
                     "I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] >>";}
                   first start;
                   then assign patient_bolus_rate.itm.value := myRx.patient_bolus_rate {
                     @Assert{k=AssertKind::post; f="<< I[[patient_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] >>";} }
                   then send patient_bolus_rate.itm via patient_bolus_rate;
                   then done;
                 }
                 action basal_rate_out {
                   @Assert{k=AssertKind::post; f="<< I[[basal_rate::itm::value,now]] = "+
                     "I[[iPCA_Assertions::BASAL_RATE,now]] >>";}
                   first start;
                   then assign basal_rate.itm.value := myRx.basal_flow_rate {
                     @Assert{k=AssertKind::post; f="<< I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]] >>";} }
                   then send basal_rate.itm via basal_rate;
                   then done;
                 }
                 action minimum_time_between_bolus_out {
                   @Assert{k=AssertKind::post; f="<< realOf(I[[minimum_time_between_bolus::itm::value,now]]) = "+
                     "realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>";}
                   first start;
                   then assign minimum_time_between_bolus.itm.value := myRx.minimum_time_between_bolus {
                     @Assert{k=AssertKind::post; f="<< realOf(I[[minimum_time_between_bolus::itm::value,now]]) = "+
                       "realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>";} }
                   then send minimum_time_between_bolus.itm via minimum_time_between_bolus;
                   then done;
                 }
                 first okay then joined;
                 first vtbi_out then joined;
                 first square_bolus_rate_out then joined;
                 first max_drug_per_hour_out then joined;
                 first patient_bolus_rate_out then joined;
                 first basal_rate_out then joined;
                 first minimum_time_between_bolus_out then joined;
                 join joined;
                 then done;
Q [1953] << Rx_APPROVED() >>
```

Reduced in `PC_1` (its obligations derived from `Prescription_Checker.i::oksoft`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::badsoft

Prescription_Checker.i: <<M(HardLimitsMet) and x>> A <<M(SoftLimit)>> for badsoft: HardLimitsMet-[x]->SoftLimit{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [2137] first start;
         then send new AadlEvent() via soft_limit_warning {
           @Assert{k=AssertKind::pre; f="<< SOFT_LIMIT_VIOLATED() and Rx_VALID() and "+
             "AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED() and "+
             "AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >>";} }
         then done;
Q [1955] << SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION() >>
```

Reduced in `PC_1` (its obligations derived from `Prescription_Checker.i::badsoft`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::yessoft

Prescription_Checker.i: <<M(SoftLimit) and x>> A <<M(OutputRx)>> for yessoft: SoftLimit-[x]->OutputRx{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [2149] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via confirm_soft_limit_exception {
                   @Assert{k=AssertKind::post; f="<< SOFT_LIMIT_VIOLATED() and Rx_VALID() and "+
                     "AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED() and "+
                     "AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and confirm_soft_limit_exception@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then okay;
                     then vtbi_out;
                     then square_bolus_rate_out;
                     then max_drug_per_hour_out;
                     then patient_bolus_rate_out;
                     then basal_rate_out;
                     then minimum_time_between_bolus_out;
                   action okay {
                     first start;
                     then send new AadlEvent() via prescription_okay;
                     then done;
                   }
                   action vtbi_out {
                     @Assert{k=AssertKind::post; f="<< I[[vtbi::itm::value,now]] = "+
                       "I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >>";}
                     first start;
                     then assign vtbi.itm.value := myRx.vtbi {
                       @Assert{k=AssertKind::post; f="<< I[[vtbi::itm::value,now]] = I[[iPCA_Assertions::PRESCRIBED_VTBI,now]] >>";} }
                     then send vtbi.itm via vtbi;
                     then done;
                   }
                   action square_bolus_rate_out {
                     @Assert{k=AssertKind::post; f="<< I[[square_bolus_rate::itm::value,now]] = "+
                       "I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >>";}
                     first start;
                     then assign square_bolus_rate.itm.value := myDrugRecord.square_bolus_rate_typical {
                       @Assert{k=AssertKind::post; f="<< I[[square_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]] >>";} }
                     then send square_bolus_rate.itm via square_bolus_rate;
                     then done;
                   }
                   action max_drug_per_hour_out {
                     @Assert{k=AssertKind::post; f="<< I[[max_drug_per_hour::itm::value,now]] = "+
                       "I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >>";}
                     first start;
                     then assign max_drug_per_hour.itm.value := myRx.max_drug_per_hour {
                       @Assert{k=AssertKind::post; f="<< I[[max_drug_per_hour::itm::value,now]] = I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]] >>";} }
                     then send max_drug_per_hour.itm via max_drug_per_hour;
                     then done;
                   }
                   action patient_bolus_rate_out {
                     @Assert{k=AssertKind::post; f="<< I[[patient_bolus_rate::itm::value,now]] = "+
                       "I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] >>";}
                     first start;
                     then assign patient_bolus_rate.itm.value := myRx.patient_bolus_rate {
                       @Assert{k=AssertKind::post; f="<< I[[patient_bolus_rate::itm::value,now]] = I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]] >>";} }
                     then send patient_bolus_rate.itm via patient_bolus_rate;
                     then done;
                   }
                   action basal_rate_out {
                     @Assert{k=AssertKind::post; f="<< I[[basal_rate::itm::value,now]] = "+
                       "I[[iPCA_Assertions::BASAL_RATE,now]] >>";}
                     first start;
                     then assign basal_rate.itm.value := myRx.basal_flow_rate {
                       @Assert{k=AssertKind::post; f="<< I[[basal_rate::itm::value,now]] = I[[iPCA_Assertions::BASAL_RATE,now]] >>";} }
                     then send basal_rate.itm via basal_rate;
                     then done;
                   }
                   action minimum_time_between_bolus_out {
                     @Assert{k=AssertKind::post; f="<< realOf(I[[minimum_time_between_bolus::itm::value,now]]) = "+
                       "realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>";}
                     first start;
                     then assign minimum_time_between_bolus.itm.value := myRx.minimum_time_between_bolus {
                       @Assert{k=AssertKind::post; f="<< realOf(I[[minimum_time_between_bolus::itm::value,now]]) = "+
                         "realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]) >>";} }
                     then send minimum_time_between_bolus.itm via minimum_time_between_bolus;
                     then done;
                   }
                   first okay then joined;
                   first vtbi_out then joined;
                   first square_bolus_rate_out then joined;
                   first max_drug_per_hour_out then joined;
                   first patient_bolus_rate_out then joined;
                   first basal_rate_out then joined;
                   first minimum_time_between_bolus_out then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [1953] << Rx_APPROVED() >>
```

Reduced in `PC_1` (its obligations derived from `Prescription_Checker.i::yessoft`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::nosoft

Prescription_Checker.i: <<M(SoftLimit) and x>> A <<M(WaitForRx)>> for nosoft: SoftLimit-[x]->WaitForRx{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [2243] first start;
         then accept AadlEvent via reject_soft_limit_exception {
           @Assert{k=AssertKind::post; f="<< SOFT_LIMIT_VIOLATED() and Rx_VALID() and "+
             "AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED() and "+
             "AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and reject_soft_limit_exception@now >>";} }
         then done;
Q [1944] << true >>
```

Reduced in `PC_1` (its obligations derived from `Prescription_Checker.i::nosoft`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::inactive

Prescription_Checker.i: <<M(SoftLimit) and x>> A <<M(WaitForRx)>> for inactive: SoftLimit-[x]->WaitForRx{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1955] << (SOFT_LIMIT_VIOLATED() and Rx_VALID() and AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED()
                and AXIOM_Rx_IS_INTENDED_PRESCRIPTION())
            and (long_pause@now and (exists v~Item that
                                       v in I[[long_pause::incomingBuffer::elements,now]]))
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
S [2256] first start;
         then accept AadlEvent via long_pause;
         then done;
Q [1944] << true >>
```

Reduced in `PC_1` (its obligations derived from `Prescription_Checker.i::inactive`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::late_confirm

Prescription_Checker.i: <<M(WaitForRx) and x>> A <<M(WaitForRx)>> for late_confirm: WaitForRx-[x]->WaitForRx{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2262] << (confirm_soft_limit_exception@now and (exists v~Item that
                  v in I[[confirm_soft_limit_exception::incomingBuffer::elements,now]]))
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
S [2266] first start;
         then accept AadlEvent via confirm_soft_limit_exception;
         then done;
Q [1944] << true >>
```

Reduced in `PC_1` (its obligations derived from `Prescription_Checker.i::late_confirm`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::late_reject

Prescription_Checker.i: <<M(WaitForRx) and x>> A <<M(WaitForRx)>> for late_reject: WaitForRx-[x]->WaitForRx{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2272] << (reject_soft_limit_exception@now and (exists v~Item that
                  v in I[[reject_soft_limit_exception::incomingBuffer::elements,now]]))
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
S [2276] first start;
         then accept AadlEvent via reject_soft_limit_exception;
         then done;
Q [1944] << true >>
```

Reduced in `PC_1` (its obligations derived from `Prescription_Checker.i::late_reject`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::quit_WaitForRx

Prescription_Checker.i: <<M(WaitForRx) and x>> A <<M(Done)>> for quit_WaitForRx: WaitForRx-[x]->Done{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2282] << (quit@now and (exists v~Item that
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
S [2286] first start;
         then accept AadlEvent via quit {
           @Assert{k=AssertKind::post; f="<< quit@now >>";} }
         then done;
Q [1963] << true >>
```

Reduced in `PC_1` (its obligations derived from `Prescription_Checker.i::quit_WaitForRx`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::quit_GettingDrugRecord

Prescription_Checker.i: <<M(GettingDrugRecord) and x>> A <<M(Done)>> for quit_GettingDrugRecord: GettingDrugRecord-[x]->Done{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2293] << (quit@now and (exists v~Item that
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
S [2297] first start;
         then accept AadlEvent via quit {
           @Assert{k=AssertKind::post; f="<< quit@now >>";} }
         then done;
Q [1963] << true >>
```

Reduced in `PC_1` (its obligations derived from `Prescription_Checker.i::quit_GettingDrugRecord`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::quit_OutputRx

Prescription_Checker.i: <<M(OutputRx) and x>> A <<M(Done)>> for quit_OutputRx: OutputRx-[x]->Done{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1953] << Rx_APPROVED()
            and (quit@now and (exists v~Item that
                                 v in I[[quit::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(OutputRx) ., now are
                   not (quit@u and (exists v~Item that
                                      v in I[[quit::incomingBuffer::elements,u]]))) >>
S [2308] first start;
         then accept AadlEvent via quit {
           @Assert{k=AssertKind::post; f="<< Rx_APPROVED() and quit@now >>";} }
         then done;
Q [1963] << true >>
```

Reduced in `PC_1` (its obligations derived from `Prescription_Checker.i::quit_OutputRx`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::quit_SoftLimit

Prescription_Checker.i: <<M(SoftLimit) and x>> A <<M(Done)>> for quit_SoftLimit: SoftLimit-[x]->Done{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [2319] first start;
         then accept AadlEvent via quit {
           @Assert{k=AssertKind::post; f="<< SOFT_LIMIT_VIOLATED() and Rx_VALID() and "+
             "AXIOM_Rx_EQUIV() and not HARD_LIMIT_VIOLATED() and "+
             "AXIOM_Rx_IS_INTENDED_PRESCRIPTION() and quit@now >>";} }
         then done;
Q [1963] << true >>
```

Reduced in `PC_1` (its obligations derived from `Prescription_Checker.i::quit_SoftLimit`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Prescription_Checker.i::quit_BadRx

Prescription_Checker.i: <<M(BadRx) and x>> A <<M(Done)>> for quit_BadRx: BadRx-[x]->Done{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1959] << (NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) or not Rx_VALID()
                or HARD_LIMIT_VIOLATED() or (SOFT_LIMIT_VIOLATED()
                and I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false))
            and (quit@now and (exists v~Item that
                                 v in I[[quit::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(BadRx) ., now are
                   not (quit@u and (exists v~Item that
                                      v in I[[quit::incomingBuffer::elements,u]]))) >>
S [2332] first start;
         then accept AadlEvent via quit {
           @Assert{k=AssertKind::post; f="<< "+
             "(NDF(valNat(I[[iPCA_Properties::Drug_Library_Size,now]])) or not Rx_VALID() or "+
             "HARD_LIMIT_VIOLATED() or (SOFT_LIMIT_VIOLATED() and "+
             "I[[iPCA_Assertions::CLINICIAN_APPROVED_SOFT_LIMIT,now]] = false)) and quit@now >>";} }
         then done;
Q [1963] << true >>
```

Reduced in `PC_1` (its obligations derived from `Prescription_Checker.i::quit_BadRx`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end PC_0.Prescription_Checker.i
