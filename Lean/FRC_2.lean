import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# FRC_2:  FRC_1.po with atomic actions reduced

Generated from `FRC_2.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace FRC_2.Flow_Rate_Checker.i

/-- Flow_Rate_Checker.i: Serban's Theorem:  disjunction of execute conditions leaving state compare, <<M(compare)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [4106] << COUNTS(1) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
S [4105] ->
Q [4140] << ((I[[pumping_mode::itm::value,now]] = I[[Flow_Rate_Checker::last_mode,now]])
                and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
                realOf(I[[Flow_Rate_Checker::last_setting,now]])))
            or ((not (I[[pumping_mode::itm::value,now]] = I[[Flow_Rate_Checker::last_mode,now]]))
                or (not (realOf(I[[infusion_flow_rate::itm::value,now]]) =
                realOf(I[[Flow_Rate_Checker::last_setting,now]])))) >>
``` -/
theorem compare_serban : holds (cond% << compare_serban :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    (((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0)
    implies
    (((I[[pumping_mode::itm::value,now]] = I[[Flow_Rate_Checker::last_mode,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      or ((not (I[[pumping_mode::itm::value,now]] = I[[Flow_Rate_Checker::last_mode,now]]))
      or (not (realOf(I[[infusion_flow_rate::itm::value,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  clear hA hP
  exact (Classical.em _).imp id not_and_or.mp

/-- Flow_Rate_Checker.i: Serban's Theorem:  disjunction of execute conditions leaving state count, <<M(count)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [4109] << COUNTS(1) and CURRENT() >>
S [4108] ->
Q [4173] << (realOf(I[[downstream_flow_rate::itm::value,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) + (1 / 7200000000))
            or (realOf(I[[downstream_flow_rate::itm::value,now]]) <
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) - (1 / 7200000000))
            or ((realOf(I[[downstream_flow_rate::itm::value,now]]) <=
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) + (1 / 7200000000))
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) >=
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) - (1 / 7200000000))) >>
``` -/
theorem count_serban : holds (cond% << count_serban :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    (((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
    implies
    ((realOf(I[[downstream_flow_rate::itm::value,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (1 / 7200000000)) or (realOf(I[[downstream_flow_rate::itm::value,now]]) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) - (1 / 7200000000))
      or ((realOf(I[[downstream_flow_rate::itm::value,now]]) <= realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (1 / 7200000000)) and (realOf(I[[downstream_flow_rate::itm::value,now]]) >=
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) - (1 / 7200000000))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  clear hA hP
  exact (lt_or_ge _ _).imp id fun h => (lt_or_ge _ _).imp id fun h' => ⟨h, h'⟩

/-- Flow_Rate_Checker.i: Serban's Theorem:  disjunction of execute conditions leaving state judge, <<M(judge)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [4111] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() >>
S [4110] ->
Q [4250] << (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)
            or (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)
            or (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus)
            or (((not (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal))
                and (not (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)))
                and (not (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus))) >>
``` -/
theorem judge_serban : holds (cond% << judge_serban :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    (((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
    implies
    ((I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)
      or (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)
      or (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus)
      or (((not (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal))
      and (not (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)))
      and (not (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  clear hA hP
  by_contra hn
  exact hn (Or.inr (Or.inr (Or.inr ⟨⟨fun h => hn (Or.inl h), fun h => hn (Or.inr (Or.inl h))⟩,
    fun h => hn (Or.inr (Or.inr (Or.inl h)))⟩)))

/-- Flow_Rate_Checker.i: Serban's Theorem:  disjunction of execute conditions leaving state judge_basal, <<M(judge_basal)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [4114] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal >>
S [4113] ->
Q [4272] << ((I[[Flow_Rate_Checker::num_over,now]] > 60000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (I[[Flow_Rate_Checker::num_over,now]] > 0))
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2)))
            or ((I[[Flow_Rate_Checker::num_under,now]] > 60000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) <= 0))
                and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) >
                0)))
            or (((I[[Flow_Rate_Checker::num_over,now]] <= 60000 + 1)
                and (I[[Flow_Rate_Checker::num_under,now]] <= 60000 + 1))
                and ((I[[Flow_Rate_Checker::num_settled,now]] <= 200)
                or (((I[[Flow_Rate_Checker::num_over,now]] = 0)
                or (realOf(I[[downstream_flow_rate::itm::value,now]]) <=
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))
                and ((realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) > 0)
                or (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) <=
                0))))) >>
``` -/
theorem judge_basal_serban : holds (cond% << judge_basal_serban :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    (((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)
    implies
    (((I[[Flow_Rate_Checker::num_over,now]] > 60000 + 1) or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
      and (I[[Flow_Rate_Checker::num_over,now]] > 0)) and (realOf(I[[downstream_flow_rate::itm::value,now]]) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))) or
      ((I[[Flow_Rate_Checker::num_under,now]] > 60000 + 1) or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
      and (realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) <= 0))
      and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) > 0)))
      or (((I[[Flow_Rate_Checker::num_over,now]] <= 60000 + 1) and (I[[Flow_Rate_Checker::num_under,now]] <= 60000 + 1))
      and ((I[[Flow_Rate_Checker::num_settled,now]] <= 200) or (((I[[Flow_Rate_Checker::num_over,now]] = 0)
      or (realOf(I[[downstream_flow_rate::itm::value,now]]) <= realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))
      and ((realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) > 0)
      or (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) <= 0))))))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have gt : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLt (ofInt n) x → n < valNat x := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLt_ofInt.mp h1
    omega
  have le : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLe x (ofInt n) → valNat x ≤ n := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLe_ofInt.mp h1
    omega
  clear hP
  obtain ⟨a, ha⟩ := nat hi1
  obtain ⟨b, hb⟩ := nat hi2
  obtain ⟨c, hc⟩ := nat hi3
  have hbig : ((60000 : Set Item) + 1) = ofInt (60001 : ℤ) := (ofInt_add 60000 1).trans (congrArg ofInt (by norm_num))
  rw [ha, hb, hc, hbig]
  have t : ∀ (x : ℕ) (n : ℤ), SFS.IntLt (ofInt n) (ofInt x) ∨ SFS.IntLe (ofInt x) (ofInt n) :=
    fun x n => (lt_or_ge n (x : ℤ)).imp intLt_ofInt.mpr intLe_ofInt.mpr
  have z : SFS.IntLt (0 : Set Item) (ofInt b) ∨ ofInt b = (0 : Set Item) := by
    rcases Nat.eq_zero_or_pos b with h | h
    · exact Or.inr (congrArg ofInt (by exact_mod_cast h))
    · exact Or.inl (intLt_ofInt.mpr (by exact_mod_cast h))
  rcases t b 60001 with h1 | h1
  · exact Or.inl (Or.inl h1)
  rcases t c 60001 with h2 | h2
  · exact Or.inr (Or.inl (Or.inl h2))
  rcases t a 200 with h3 | h3
  swap
  · exact Or.inr (Or.inr ⟨⟨h1, h2⟩, Or.inl h3⟩)
  by_contra hn
  have a1 := fun h : _ ∧ _ => hn (Or.inl (Or.inr ⟨⟨h3, h.1⟩, h.2⟩))
  have a2 := fun h : _ ∧ _ => hn (Or.inr (Or.inl (Or.inr ⟨⟨h3, h.1⟩, h.2⟩)))
  exact hn (Or.inr (Or.inr ⟨⟨h1, h2⟩, Or.inr
    ⟨(not_and_or.mp a1).imp (fun h => z.resolve_left h) not_lt.mp,
      (not_and_or.mp a2).imp not_le.mp not_lt.mp⟩⟩))

/-- Flow_Rate_Checker.i: Serban's Theorem:  disjunction of execute conditions leaving state judge_bolus, <<M(judge_bolus)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [4118] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus >>
S [4117] ->
Q [4310] << ((I[[Flow_Rate_Checker::num_over,now]] > 2000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (I[[Flow_Rate_Checker::num_over,now]] > 0))
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2)))
            or ((I[[Flow_Rate_Checker::num_under,now]] > 2000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) <= 0))
                and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) >
                0)))
            or (((I[[Flow_Rate_Checker::num_over,now]] <= 2000 + 1)
                and (I[[Flow_Rate_Checker::num_under,now]] <= 2000 + 1))
                and ((I[[Flow_Rate_Checker::num_settled,now]] <= 200)
                or (((I[[Flow_Rate_Checker::num_over,now]] = 0)
                or (realOf(I[[downstream_flow_rate::itm::value,now]]) <=
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))
                and ((realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) > 0)
                or (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) <=
                0))))) >>
``` -/
theorem judge_bolus_serban : holds (cond% << judge_bolus_serban :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    (((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)
    implies
    (((I[[Flow_Rate_Checker::num_over,now]] > 2000 + 1) or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
      and (I[[Flow_Rate_Checker::num_over,now]] > 0)) and (realOf(I[[downstream_flow_rate::itm::value,now]]) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))) or
      ((I[[Flow_Rate_Checker::num_under,now]] > 2000 + 1) or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
      and (realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) <= 0))
      and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) > 0)))
      or (((I[[Flow_Rate_Checker::num_over,now]] <= 2000 + 1) and (I[[Flow_Rate_Checker::num_under,now]] <= 2000 + 1))
      and ((I[[Flow_Rate_Checker::num_settled,now]] <= 200) or (((I[[Flow_Rate_Checker::num_over,now]] = 0)
      or (realOf(I[[downstream_flow_rate::itm::value,now]]) <= realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))
      and ((realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) > 0)
      or (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) <= 0))))))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have gt : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLt (ofInt n) x → n < valNat x := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLt_ofInt.mp h1
    omega
  have le : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLe x (ofInt n) → valNat x ≤ n := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLe_ofInt.mp h1
    omega
  clear hP
  obtain ⟨a, ha⟩ := nat hi1
  obtain ⟨b, hb⟩ := nat hi2
  obtain ⟨c, hc⟩ := nat hi3
  have hbig : ((2000 : Set Item) + 1) = ofInt (2001 : ℤ) := (ofInt_add 2000 1).trans (congrArg ofInt (by norm_num))
  rw [ha, hb, hc, hbig]
  have t : ∀ (x : ℕ) (n : ℤ), SFS.IntLt (ofInt n) (ofInt x) ∨ SFS.IntLe (ofInt x) (ofInt n) :=
    fun x n => (lt_or_ge n (x : ℤ)).imp intLt_ofInt.mpr intLe_ofInt.mpr
  have z : SFS.IntLt (0 : Set Item) (ofInt b) ∨ ofInt b = (0 : Set Item) := by
    rcases Nat.eq_zero_or_pos b with h | h
    · exact Or.inr (congrArg ofInt (by exact_mod_cast h))
    · exact Or.inl (intLt_ofInt.mpr (by exact_mod_cast h))
  rcases t b 2001 with h1 | h1
  · exact Or.inl (Or.inl h1)
  rcases t c 2001 with h2 | h2
  · exact Or.inr (Or.inl (Or.inl h2))
  rcases t a 200 with h3 | h3
  swap
  · exact Or.inr (Or.inr ⟨⟨h1, h2⟩, Or.inl h3⟩)
  by_contra hn
  have a1 := fun h : _ ∧ _ => hn (Or.inl (Or.inr ⟨⟨h3, h.1⟩, h.2⟩))
  have a2 := fun h : _ ∧ _ => hn (Or.inr (Or.inl (Or.inr ⟨⟨h3, h.1⟩, h.2⟩)))
  exact hn (Or.inr (Or.inr ⟨⟨h1, h2⟩, Or.inr
    ⟨(not_and_or.mp a1).imp (fun h => z.resolve_left h) not_lt.mp,
      (not_and_or.mp a2).imp not_le.mp not_lt.mp⟩⟩))

/-- Flow_Rate_Checker.i: Serban's Theorem:  disjunction of execute conditions leaving state judge_square_bolus, <<M(judge_square_bolus)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [4122] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus >>
S [4121] ->
Q [4348] << ((I[[Flow_Rate_Checker::num_over,now]] > 12000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (I[[Flow_Rate_Checker::num_over,now]] > 0))
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2)))
            or ((I[[Flow_Rate_Checker::num_under,now]] > 12000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) <= 0))
                and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) >
                0)))
            or (((I[[Flow_Rate_Checker::num_over,now]] <= 12000 + 1)
                and (I[[Flow_Rate_Checker::num_under,now]] <= 12000 + 1))
                and ((I[[Flow_Rate_Checker::num_settled,now]] <= 200)
                or (((I[[Flow_Rate_Checker::num_over,now]] = 0)
                or (realOf(I[[downstream_flow_rate::itm::value,now]]) <=
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))
                and ((realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) > 0)
                or (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) <=
                0))))) >>
``` -/
theorem judge_square_bolus_serban : holds (cond% << judge_square_bolus_serban :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    (((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus)
    implies
    (((I[[Flow_Rate_Checker::num_over,now]] > 12000 + 1) or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
      and (I[[Flow_Rate_Checker::num_over,now]] > 0)) and (realOf(I[[downstream_flow_rate::itm::value,now]]) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))) or
      ((I[[Flow_Rate_Checker::num_under,now]] > 12000 + 1) or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
      and (realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) <= 0))
      and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) > 0)))
      or (((I[[Flow_Rate_Checker::num_over,now]] <= 12000 + 1) and (I[[Flow_Rate_Checker::num_under,now]] <= 12000 + 1))
      and ((I[[Flow_Rate_Checker::num_settled,now]] <= 200) or (((I[[Flow_Rate_Checker::num_over,now]] = 0)
      or (realOf(I[[downstream_flow_rate::itm::value,now]]) <= realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))
      and ((realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) > 0)
      or (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) <= 0))))))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have gt : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLt (ofInt n) x → n < valNat x := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLt_ofInt.mp h1
    omega
  have le : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLe x (ofInt n) → valNat x ≤ n := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLe_ofInt.mp h1
    omega
  clear hP
  obtain ⟨a, ha⟩ := nat hi1
  obtain ⟨b, hb⟩ := nat hi2
  obtain ⟨c, hc⟩ := nat hi3
  have hbig : ((12000 : Set Item) + 1) = ofInt (12001 : ℤ) := (ofInt_add 12000 1).trans (congrArg ofInt (by norm_num))
  rw [ha, hb, hc, hbig]
  have t : ∀ (x : ℕ) (n : ℤ), SFS.IntLt (ofInt n) (ofInt x) ∨ SFS.IntLe (ofInt x) (ofInt n) :=
    fun x n => (lt_or_ge n (x : ℤ)).imp intLt_ofInt.mpr intLe_ofInt.mpr
  have z : SFS.IntLt (0 : Set Item) (ofInt b) ∨ ofInt b = (0 : Set Item) := by
    rcases Nat.eq_zero_or_pos b with h | h
    · exact Or.inr (congrArg ofInt (by exact_mod_cast h))
    · exact Or.inl (intLt_ofInt.mpr (by exact_mod_cast h))
  rcases t b 12001 with h1 | h1
  · exact Or.inl (Or.inl h1)
  rcases t c 12001 with h2 | h2
  · exact Or.inr (Or.inl (Or.inl h2))
  rcases t a 200 with h3 | h3
  swap
  · exact Or.inr (Or.inr ⟨⟨h1, h2⟩, Or.inl h3⟩)
  by_contra hn
  have a1 := fun h : _ ∧ _ => hn (Or.inl (Or.inr ⟨⟨h3, h.1⟩, h.2⟩))
  have a2 := fun h : _ ∧ _ => hn (Or.inr (Or.inl (Or.inr ⟨⟨h3, h.1⟩, h.2⟩)))
  exact hn (Or.inr (Or.inr ⟨⟨h1, h2⟩, Or.inr
    ⟨(not_and_or.mp a1).imp (fun h => z.resolve_left h) not_lt.mp,
      (not_and_or.mp a2).imp not_le.mp not_lt.mp⟩⟩))

/-- Flow_Rate_Checker.i: <<M(powerOn) and x>> -> <<M(checking)>> for begin: powerOn-[x]->checking{}

`P implies Q` at every instant `now`.

```
P [4093] << I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
                and realOf(I[[Flow_Rate_Checker::last_setting,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 1
                and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0
                and (I[[Flow_Rate_Checker::MODE,now]])^0 = PumpingMode::Off
                and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^0 = 0
                and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 = 0 >>
S [4131] ->
Q [4103] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
``` -/
theorem begin : holds (cond% << begin :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off and realOf(I[[Flow_Rate_Checker::last_setting,now]]) = 0
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 1 and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0
      and valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0 and (I[[Flow_Rate_Checker::MODE,now]])^0 = PumpingMode::Off
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^0 = 0 and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 = 0)
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0)) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  obtain ⟨hl, hls, h1, h2, h3, hD, hS, hM⟩ := hP
  have hct : (0 : ℝ) < realOf (Get Q ct now) := lt_of_lt_of_eq (by norm_num) hTol.symm
  -- the one sample before operation:  off, and no flow, so none is out of tolerance
  refine ⟨⟨⟨fun s h => ?_, Or.inl hl⟩, ⟨⟨fun s h => ?_, fun s h => ?_⟩, fun h => ?_⟩,
    ⟨⟨fun s h => ?_, fun s h => ?_⟩, fun h => ?_⟩⟩, lt_of_lt_of_eq Nat.one_pos h1.symm⟩
  · obtain rfl : s = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq h h1)
    exact ⟨hD.trans hl.symm, (hS.trans hls.symm : _)⟩
  · exact absurd (lt_of_lt_of_eq h h2) (Nat.not_lt_zero s)
  · exact absurd (lt_of_lt_of_eq h h2) (Nat.not_lt_zero s)
  · have h4 : realOf (Get F ls now) + realOf (Get Q ct now) < realOf (Get F M (ago P now 0)) :=
      h.2 0 (Nat.succ_pos _)
    have hls' : realOf (Get F ls now) = 0 := hls.trans (by norm_num)
    have hM' : realOf (Get F M (ago P now 0)) = 0 := hM.trans (by norm_num)
    linarith
  · exact absurd (lt_of_lt_of_eq h h3) (Nat.not_lt_zero s)
  · exact absurd (lt_of_lt_of_eq h h3) (Nat.not_lt_zero s)
  · have h4 : realOf (Get F M (ago P now 0)) < realOf (Get F ls now) - realOf (Get Q ct now) :=
      h.2 0 (Nat.succ_pos _)
    have hls' : realOf (Get F ls now) = 0 := hls.trans (by norm_num)
    have hM' : realOf (Get F M (ago P now 0)) = 0 := hM.trans (by norm_num)
    linarith

/-- Flow_Rate_Checker.i: <<AGED(M(checking)) and x>> -> <<M(compare)>> for each_period: checking-[x]->compare{}

`P implies Q` at every instant `now`.

```
P [4103] << ((((forall s~Nat are
                  s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]))
                      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-((s + 0) + 1)) =
                      I[[Flow_Rate_Checker::last_mode,now]]
                      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-((s + 0) + 1)) =
                      realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
                      or not (forall s~Nat are
                                s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
                                    implies ((I[[Flow_Rate_Checker::MODE,now]])^(-((s + 0) + 1)) =
                                    I[[Flow_Rate_Checker::last_mode,now]]
                                    and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-((s + 0) +
                                    1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))))
                                    and (((forall s~Nat are
                                             s < ((valNat(I[[Flow_Rate_Checker::num_over,now]])))
                                                 implies
                                                 ((I[[Flow_Rate_Checker::MODE,now]])^(-((s + 0) +
                                                 1)) = I[[Flow_Rate_Checker::last_mode,now]]
                                                 and
                                                 (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-((s
                                                 + 0) + 1)) =
                                                 realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                                                 and (forall s~Nat are
                                                       s <
                                                      (valNat(I[[Flow_Rate_Checker::num_over,now]]))
                                                           implies
                                                (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-((s
                                                           + 0) + 1)) >
                                                    realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                           + realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
                                                           and not ((forall s~Nat are
                                                                 s <
                                                      ((valNat(I[[Flow_Rate_Checker::num_over,now]])
                                                                     + 1))
                                                                     implies
                                                           ((I[[Flow_Rate_Checker::MODE,now]])^(-((s
                                                                     + 0) + 1)) =
                                                               I[[Flow_Rate_Checker::last_mode,now]]
                                                                     and
                                                 (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-((s
                                                                     + 0) + 1)) =
                                                  realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                                                                     and (forall s~Nat are
                                                                           s <
                                                       (valNat(I[[Flow_Rate_Checker::num_over,now]])
                                                                               + 1)
                                                                               implies
                                                (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-((s
                                                                               + 0) + 1)) >
                                                    realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                                               + realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
                                                                               and
                                                                               (((forall s~Nat are
                                                                                     s <
                                                   ((valNat(I[[Flow_Rate_Checker::num_under,now]])))
                                                                                         implies
                                                           ((I[[Flow_Rate_Checker::MODE,now]])^(-((s
                                                                                         + 0) + 1))
                                                                                         = I[[Flow_Rate_Checker::last_mode,now]]
                                                                                         and
                                                 (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-((s
                                                                                         + 0) + 1))
                                                                                         = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                                                                                         and
                                                                                         (forall
                                                                                         s~Nat are
                                                                                               s <
                                                     (valNat(I[[Flow_Rate_Checker::num_under,now]]))
                                                                                             implies
                                                (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-((s
                                                                                                   + 0)
                                                                                                   + 1))
                                                                                                   < realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                                                                   - realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
                                                                                                 and
                                                                                                 not
                                                                                            ((forall
                                                                                               s~Nat
                                                                                                 are
                                                                                                  s <
                                                     ((valNat(I[[Flow_Rate_Checker::num_under,now]])
                                                                                                   + 1))
                                                                                             implies
                                                           ((I[[Flow_Rate_Checker::MODE,now]])^(-((s
                                                                                                   + 0)
                                                                                                   + 1))
                                                                                                   = I[[Flow_Rate_Checker::last_mode,now]]
                                                                                                 and
                                                 (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-((s
                                                                                                   + 0)
                                                                                                   + 1))
                                                                                                   = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                                                                                                 and
                                                                                             (forall
                                                                                               s~Nat
                                                                                                 are
                                                                                                   s <
                                                      (valNat(I[[Flow_Rate_Checker::num_under,now]])
                                                                                                   + 1)
                                                                                             implies
                                                (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-((s
                                                                                                   + 0)
                                                                                                   + 1))
                                                                                                   < realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                                                                   - realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
                                                                                                 and
                                                     valNat(I[[Flow_Rate_Checker::num_settled,now]])
                                                                                                   > 0)
            and ElapsedSince(checking,realOf(I[[Flow_Rate_Checker::period_s,now]]),now)
            and (forall u~Instant in birth(checking) ., now are
                   not ElapsedSince(checking,realOf(I[[Flow_Rate_Checker::period_s,u]]),u)) >>
S [4135] ->
Q [4106] << COUNTS(1) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
``` -/
theorem each_period : holds (cond% << each_period : checking~Occurrence :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]))
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-((s + 0) + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-((s + 0) + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-((s + 0) + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-((s + 0) + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      ((valNat(I[[Flow_Rate_Checker::num_over,now]]))) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-((s + 0) + 1)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-((s + 0) + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      (valNat(I[[Flow_Rate_Checker::num_over,now]])) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-((s + 0) +
      1)) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < ((valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1))
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-((s + 0) + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-((s + 0) + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1) implies
      (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-((s + 0) + 1)) > realOf(I[[Flow_Rate_Checker::last_setting,now]])
      + realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < ((valNat(I[[Flow_Rate_Checker::num_under,now]])))
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-((s + 0) + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-((s + 0) + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      (valNat(I[[Flow_Rate_Checker::num_under,now]])) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-((s + 0)
      + 1)) < realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < ((valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1))
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-((s + 0) + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-((s + 0) + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1) implies
      (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-((s + 0) + 1)) < realOf(I[[Flow_Rate_Checker::last_setting,now]])
      - realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0) and
      ElapsedSince(checking,realOf(I[[Flow_Rate_Checker::period_s,now]]),now)
      and (forall u~Instant in birth(checking) ., now are not
      ElapsedSince(checking,realOf(I[[Flow_Rate_Checker::period_s,u]]),u)))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the dispatch's precondition is AGED(M(checking)):  each sample a period older
  exact hP.1

/-- Flow_Rate_Checker.i: <<M(compare) and x>> -> <<M(count)>> for same: compare-[x]->count{}

`P implies Q` at every instant `now`.

```
P [4106] << (COUNTS(1) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0)
            and ((I[[pumping_mode::itm::value,now]] = I[[Flow_Rate_Checker::last_mode,now]])
                and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
                realOf(I[[Flow_Rate_Checker::last_setting,now]]))) >>
S [4140] ->
Q [4109] << COUNTS(1) and CURRENT() >>
``` -/
theorem same : holds (cond% << same :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0) and
      ((I[[pumping_mode::itm::value,now]] = I[[Flow_Rate_Checker::last_mode,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  exact ⟨hP.1.1, hDp.trans hP.2.1, (congrArg realOf hSp).trans hP.2.2⟩

/-- Flow_Rate_Checker.i: <<P>> -> <<Q[num_settled := 0]>> for assignment (Assignment, wp) in changed.1

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::changed.1
By: Assignment
P [4106] << (COUNTS(1) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0)
            and ((not (I[[pumping_mode::itm::value,now]] = I[[Flow_Rate_Checker::last_mode,now]]))
                or (not (realOf(I[[infusion_flow_rate::itm::value,now]]) =
                realOf(I[[Flow_Rate_Checker::last_setting,now]])))) >>
S [4150] ->
Q [4151] << CHANGED() and valNat(0) = 0 >>
``` -/
theorem «changed.1.1» : holds (cond% << changed_1_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0) and
      ((not (I[[pumping_mode::itm::value,now]] = I[[Flow_Rate_Checker::last_mode,now]]))
      or (not (realOf(I[[infusion_flow_rate::itm::value,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))))
    implies
    ((not ((I[[Flow_Rate_Checker::MODE,now]])^(-1) = I[[Flow_Rate_Checker::MODE,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-1) = realOf(I[[Flow_Rate_Checker::SETTING,now]])))
      and valNat(0) = 0)) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  obtain ⟨⟨⟨⟨hs, -⟩, -⟩, hp⟩, hG⟩ := hP
  -- the last sample had last_mode and last_setting, which this one's are not
  refine ⟨fun h => ?_, valNat_ofInt 0⟩
  have h1 := hs 0 hp
  rcases hG with hG | hG
  · exact hG (hDp.symm.trans (h.1.symm.trans h1.1))
  · exact hG ((congrArg realOf hSp).symm.trans (h.2.symm.trans h1.2))

/-- Flow_Rate_Checker.i: <<P>> -> <<Q[num_over := 0]>> for assignment (Assignment, wp) in changed.2

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::changed.2
By: Assignment
P [4151] << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 >>
S [4153] ->
Q [4154] << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 and valNat(0) = 0 >>
``` -/
theorem «changed.2.1» : holds (cond% << changed_2_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    (((not ((I[[Flow_Rate_Checker::MODE,now]])^(-1) = I[[Flow_Rate_Checker::MODE,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-1) = realOf(I[[Flow_Rate_Checker::SETTING,now]])))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0)
    implies
    ((not ((I[[Flow_Rate_Checker::MODE,now]])^(-1) = I[[Flow_Rate_Checker::MODE,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-1) = realOf(I[[Flow_Rate_Checker::SETTING,now]])))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 and valNat(0) = 0)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1, hP.2, valNat_ofInt 0⟩

/-- Flow_Rate_Checker.i: <<P>> -> <<Q[num_under := 0]>> for assignment (Assignment, wp) in changed.3

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::changed.3
By: Assignment
P [4154] << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0 >>
S [4157] ->
Q [4158] << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0 and valNat(0) = 0 >>
``` -/
theorem «changed.3.1» : holds (cond% << changed_3_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    (((not ((I[[Flow_Rate_Checker::MODE,now]])^(-1) = I[[Flow_Rate_Checker::MODE,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-1) = realOf(I[[Flow_Rate_Checker::SETTING,now]])))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0)
    implies
    ((not ((I[[Flow_Rate_Checker::MODE,now]])^(-1) = I[[Flow_Rate_Checker::MODE,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-1) = realOf(I[[Flow_Rate_Checker::SETTING,now]])))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0
      and valNat(0) = 0)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1, hP.2.1, hP.2.2, valNat_ofInt 0⟩

/-- Flow_Rate_Checker.i: <<P>> -> <<Q[last_mode := pumping_mode.itm.value]>> for assignment (Assignment, wp) in changed.4

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::changed.4
By: Assignment
P [4158] << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0 >>
S [4162] ->
Q [4163] << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0
                and I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]] >>
``` -/
theorem «changed.4.1» : holds (cond% << changed_4_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    (((not ((I[[Flow_Rate_Checker::MODE,now]])^(-1) = I[[Flow_Rate_Checker::MODE,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-1) = realOf(I[[Flow_Rate_Checker::SETTING,now]])))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0
      and valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0)
    implies
    ((not ((I[[Flow_Rate_Checker::MODE,now]])^(-1) = I[[Flow_Rate_Checker::MODE,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-1) = realOf(I[[Flow_Rate_Checker::SETTING,now]])))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0
      and valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0 and I[[Flow_Rate_Checker::MODE,now]] =
      I[[pumping_mode::itm::value,now]])) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, hDp⟩

/-- Flow_Rate_Checker.i: <<P>> -> <<Q[last_setting := infusion_flow_rate.itm.value]>> for assignment (Assignment, wp) in changed.5

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::changed.5
By: Assignment
P [4163] << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0
                and I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]] >>
S [4168] ->
Q [4109] << (((forall s~Nat are
                 s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
                     implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) =
                     I[[Flow_Rate_Checker::last_mode,now]]
                     and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
                     realOf(I[[infusion_flow_rate::itm::value,now]])))
                     and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
                     or not (forall s~Nat are
                               s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
                                   implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) =
                                   I[[Flow_Rate_Checker::last_mode,now]]
                                   and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
                                   realOf(I[[infusion_flow_rate::itm::value,now]])))))
                                   and (((forall s~Nat are
                                            s < valNat(I[[Flow_Rate_Checker::num_over,now]])
                                                implies
                                                ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) =
                                                I[[Flow_Rate_Checker::last_mode,now]]
                                                and
                                                (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s +
                                                1)) =
                                                realOf(I[[infusion_flow_rate::itm::value,now]])))
                                                and (forall s~Nat are
                                                      s <
                                                        valNat(I[[Flow_Rate_Checker::num_over,now]])
                                                          implies
                                                 (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s
                                                          + 1)) >
                                                     realOf(I[[infusion_flow_rate::itm::value,now]])
                                                          + realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
                                                          and not ((forall s~Nat are
                                                                s <
                                                       (valNat(I[[Flow_Rate_Checker::num_over,now]])
                                                                    + 1)
                                                                    implies
                                                            ((I[[Flow_Rate_Checker::MODE,now]])^(-(s
                                                                    + 1)) =
                                                               I[[Flow_Rate_Checker::last_mode,now]]
                                                                    and
                                                  (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s
                                                                    + 1)) =
                                                   realOf(I[[infusion_flow_rate::itm::value,now]])))
                                                                    and (forall s~Nat are
                                                                          s <
                                                       (valNat(I[[Flow_Rate_Checker::num_over,now]])
                                                                              + 1)
                                                                              implies
                                                 (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s
                                                                              + 1)) >
                                                     realOf(I[[infusion_flow_rate::itm::value,now]])
                                                                              + realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
                                                                              and
                                                                              (((forall s~Nat are
                                                                                    s <
                                                       valNat(I[[Flow_Rate_Checker::num_under,now]])
                                                                                        implies
                                                            ((I[[Flow_Rate_Checker::MODE,now]])^(-(s
                                                                                        + 1)) =
                                                               I[[Flow_Rate_Checker::last_mode,now]]
                                                                                        and
                                                  (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s
                                                                                        + 1)) =
                                                   realOf(I[[infusion_flow_rate::itm::value,now]])))
                                                                                        and
                                                                                        (forall
                                                                                        s~Nat are
                                                                                              s <
                                                       valNat(I[[Flow_Rate_Checker::num_under,now]])
                                                                                             implies
                                                 (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s
                                                                                                  + 1))
                                                                                                  < realOf(I[[infusion_flow_rate::itm::value,now]])
                                                                                                  - realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
                                                                                                 and
                                                                                                 not
                                                                                            ((forall
                                                                                               s~Nat
                                                                                                 are
                                                                                                  s <
                                                      (valNat(I[[Flow_Rate_Checker::num_under,now]])
                                                                                                   + 1)
                                                                                             implies
                                                            ((I[[Flow_Rate_Checker::MODE,now]])^(-(s
                                                                                                   + 1))
                                                                                                   = I[[Flow_Rate_Checker::last_mode,now]]
                                                                                                 and
                                                  (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s
                                                                                                   + 1))
                                                                                                   = realOf(I[[infusion_flow_rate::itm::value,now]])))
                                                                                                 and
                                                                                             (forall
                                                                                               s~Nat
                                                                                                 are
                                                                                                   s <
                                                      (valNat(I[[Flow_Rate_Checker::num_under,now]])
                                                                                                   + 1)
                                                                                             implies
                                                 (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s
                                                                                                   + 1))
                                                                                                   < realOf(I[[infusion_flow_rate::itm::value,now]])
                                                                                                   - realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
                                                                                                 and
                                                                   (I[[Flow_Rate_Checker::MODE,now]]
                                                                                                   = I[[Flow_Rate_Checker::last_mode,now]]
                                                                                                 and
                                                         realOf(I[[Flow_Rate_Checker::SETTING,now]])
                                                                                                   = realOf(I[[infusion_flow_rate::itm::value,now]]))
                                                                                                  >>
``` -/
theorem «changed.5.1» : holds (cond% << changed_5_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    (((not ((I[[Flow_Rate_Checker::MODE,now]])^(-1) = I[[Flow_Rate_Checker::MODE,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-1) = realOf(I[[Flow_Rate_Checker::SETTING,now]])))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0
      and valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0 and I[[Flow_Rate_Checker::MODE,now]] =
      I[[Flow_Rate_Checker::last_mode,now]])
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[infusion_flow_rate::itm::value,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[infusion_flow_rate::itm::value,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[infusion_flow_rate::itm::value,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[infusion_flow_rate::itm::value,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[infusion_flow_rate::itm::value,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[infusion_flow_rate::itm::value,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[infusion_flow_rate::itm::value,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[infusion_flow_rate::itm::value,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[infusion_flow_rate::itm::value,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[infusion_flow_rate::itm::value,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[infusion_flow_rate::itm::value,now]])))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  obtain ⟨hC, h1, h2, h3, h4⟩ := hP
  have hS := congrArg realOf hSp
  have z : ∀ {n s : ℕ} {q : Prop}, n = 0 → s < n → q := fun h h' =>
    absurd (lt_of_lt_of_eq h' h) (Nat.not_lt_zero _)
  refine ⟨⟨⟨fun s h => z h1 h, Or.inr fun h => hC ?_⟩,
    ⟨⟨fun s h => z h2 h, fun s h => z h2 h⟩, fun h => hC ?_⟩,
    ⟨⟨fun s h => z h3 h, fun s h => z h3 h⟩, fun h => hC ?_⟩⟩, h4, hS⟩
  · have h5 := h 0 (Nat.succ_pos _)
    exact ⟨h5.1.trans h4.symm, h5.2.trans hS.symm⟩
  · have h5 := h.1 0 (Nat.succ_pos _)
    exact ⟨h5.1.trans h4.symm, h5.2.trans hS.symm⟩
  · have h5 := h.1 0 (Nat.succ_pos _)
    exact ⟨h5.1.trans h4.symm, h5.2.trans hS.symm⟩

/-- Flow_Rate_Checker.i: <<P>> -> <<Q[num_settled := num_settled + 1]>> for assignment (Assignment, wp) in too_much.1

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::too_much.1
By: Assignment
P [4109] << (COUNTS(1) and CURRENT())
            and (realOf(I[[downstream_flow_rate::itm::value,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) + (1 / 7200000000)) >>
S [4179] ->
Q [4180] << ((forall s~Nat are
                s < valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1))
                    implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
                    I[[Flow_Rate_Checker::last_mode,now]]
                    and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
                    realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                    and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
                    or not (forall s~Nat are
                              s < (valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1)) + 1)
                                  implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
                                  I[[Flow_Rate_Checker::last_mode,now]]
                                  and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
                                  realOf(I[[Flow_Rate_Checker::last_setting,now]])))))
                                  and valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1)) > 0
                                  and CURRENT() and OVERS(1) and UNDERS(1)
                                  and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) >
                                  realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                                realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                  >>
``` -/
theorem «too_much.1.1» : holds (cond% << too_much_1_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (realOf(I[[downstream_flow_rate::itm::value,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (1 / 7200000000)))
    implies
    (((forall s~Nat are s < valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1))
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1)) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1)) > 0
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have suc : ∀ {x : Set Item}, SFS.IntLe 0 x → valNat (x + 1) = valNat x + 1 := by
    intro x h
    obtain ⟨k, rfl⟩ := nat h
    exact (congrArg valNat (ofInt_add k 1)).trans ((valNat_ofInt _).trans
      ((show ((k : ℤ) + 1).toNat = k + 1 by omega).trans
        (congrArg (· + 1) ((valNat_ofInt k).trans (Int.toNat_natCast k)).symm)))
  -- a run of n samples up to the last, and no longer, is with this one a run of n + 1, no longer
  have up : ∀ (p : ℕ → Prop) (n : ℕ), (∀ s, s < n → p (s + 1)) → p 0 → ∀ s, s < n + 1 → p s := by
    intro p n h h0 s hs
    rcases s with _ | s
    · exact h0
    · exact h s (by omega)
  have dn : ∀ (p : ℕ → Prop) (n : ℕ), (∀ s, s < n + 1 + 1 → p s) → ∀ s, s < n + 1 → p (s + 1) :=
    fun p n h s hs => h (s + 1) (by omega)
  let same : ℕ → Prop := fun k =>
    Get F D (ago P now k) = Get F lm now ∧ realOf (Get F S (ago P now k)) = realOf (Get F ls now)
  let hi : ℕ → Prop := fun k =>
    realOf (Get F ls now) + realOf (Get Q ct now) < realOf (Get F M (ago P now k))
  let lo : ℕ → Prop := fun k =>
    realOf (Get F M (ago P now k)) < realOf (Get F ls now) - realOf (Get Q ct now)
  obtain ⟨⟨⟨⟨hs, hs'⟩, hO, hU⟩, hC⟩, hG⟩ := hP
  have h0 : same 0 := ⟨hDf.symm.trans hC.1, (congrArg realOf hSf).symm.trans hC.2⟩
  refine ⟨⟨?_, ?_⟩, ?_, hC, hO, hU, ?_⟩
  · intro s h
    exact up same _ hs h0 s (lt_of_lt_of_eq h (suc hi1))
  · refine hs'.imp id fun h h2 => h (dn same _ fun s h3 => h2 s (lt_of_lt_of_eq h3 ?_))
    exact congrArg (· + 1) (suc hi1).symm
  · exact lt_of_lt_of_eq (Nat.succ_pos _) (suc hi1).symm
  · exact lt_of_eq_of_lt (congrArg (realOf (Get F ls now) + ·) hTol) (lt_of_lt_of_eq hG (congrArg realOf hMp).symm)

/-- Flow_Rate_Checker.i: <<P>> -> <<Q[num_over := num_over + 1]>> for assignment (Assignment, wp) in too_much.2

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::too_much.2
By: Assignment
P [4180] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and OVERS(1) and UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) >>
S [4185] ->
Q [4186] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and (((forall s~Nat are
                         s < valNat((I[[Flow_Rate_Checker::num_over,now]] + 1))
                             implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
                             I[[Flow_Rate_Checker::last_mode,now]]
                             and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                             and (forall s~Nat are
                                    s < valNat((I[[Flow_Rate_Checker::num_over,now]] + 1))
                                        implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s
                                        + 0)) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                              realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
                                        and not ((forall s~Nat are
                                              s < (valNat((I[[Flow_Rate_Checker::num_over,now]] +
                                                  1)) + 1)
                                                  implies
                                                  ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
                                                  I[[Flow_Rate_Checker::last_mode,now]]
                                                  and
                                                  (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s
                                                  + 0)) =
                                                  realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                                                  and (forall s~Nat are
                                                        s <
                                                       (valNat((I[[Flow_Rate_Checker::num_over,now]]
                                                            + 1)) + 1)
                                                            implies
                                                 (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s
                                                            + 0)) >
                                                    realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                            + realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
                                                            and UNDERS(1)
                                                            and
                                                        realOf(I[[Flow_Rate_Checker::MEASURED,now]])
                                                            > realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                            + realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                            >>
``` -/
theorem «too_much.2.1» : holds (cond% << too_much_2_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))
    implies
    (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and (((forall s~Nat are s < valNat((I[[Flow_Rate_Checker::num_over,now]] + 1))
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat((I[[Flow_Rate_Checker::num_over,now]] + 1))
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat((I[[Flow_Rate_Checker::num_over,now]] + 1)) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat((I[[Flow_Rate_Checker::num_over,now]] + 1)) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have suc : ∀ {x : Set Item}, SFS.IntLe 0 x → valNat (x + 1) = valNat x + 1 := by
    intro x h
    obtain ⟨k, rfl⟩ := nat h
    exact (congrArg valNat (ofInt_add k 1)).trans ((valNat_ofInt _).trans
      ((show ((k : ℤ) + 1).toNat = k + 1 by omega).trans
        (congrArg (· + 1) ((valNat_ofInt k).trans (Int.toNat_natCast k)).symm)))
  -- a run of n samples up to the last, and no longer, is with this one a run of n + 1, no longer
  have up : ∀ (p : ℕ → Prop) (n : ℕ), (∀ s, s < n → p (s + 1)) → p 0 → ∀ s, s < n + 1 → p s := by
    intro p n h h0 s hs
    rcases s with _ | s
    · exact h0
    · exact h s (by omega)
  have dn : ∀ (p : ℕ → Prop) (n : ℕ), (∀ s, s < n + 1 + 1 → p s) → ∀ s, s < n + 1 → p (s + 1) :=
    fun p n h s hs => h (s + 1) (by omega)
  let same : ℕ → Prop := fun k =>
    Get F D (ago P now k) = Get F lm now ∧ realOf (Get F S (ago P now k)) = realOf (Get F ls now)
  let hi : ℕ → Prop := fun k =>
    realOf (Get F ls now) + realOf (Get Q ct now) < realOf (Get F M (ago P now k))
  let lo : ℕ → Prop := fun k =>
    realOf (Get F M (ago P now k)) < realOf (Get F ls now) - realOf (Get Q ct now)
  obtain ⟨hs, hp, hC, hO, hU, hG⟩ := hP
  have h0 : same 0 := ⟨hDf.symm.trans hC.1, (congrArg realOf hSf).symm.trans hC.2⟩
  have h1 : hi 0 := lt_of_lt_of_eq hG (congrArg realOf hMf)
  refine ⟨hs, hp, hC, ⟨⟨?_, ?_⟩, ?_⟩, hU, hG⟩
  · intro s h
    exact up same _ hO.1.1 h0 s (lt_of_lt_of_eq h (suc hi2))
  · intro s h
    exact up hi _ hO.1.2 h1 s (lt_of_lt_of_eq h (suc hi2))
  · intro h
    have h3 := congrArg (· + 1) (suc hi2).symm
    exact hO.2 ⟨dn same _ fun s h2 => h.1 s (lt_of_lt_of_eq h2 h3),
      dn hi _ fun s h2 => h.2 s (lt_of_lt_of_eq h2 h3)⟩

/-- Flow_Rate_Checker.i: <<P>> -> <<Q[num_under := 0]>> for assignment (Assignment, wp) in too_much.3

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::too_much.3
By: Assignment
P [4186] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and OVERS(0) and UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) >>
S [4191] ->
Q [4111] << (SETTLED(0) and OVERS(0) and (((forall s~Nat are
                                              s < valNat(0)
                                                  implies
                                                  ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
                                                  I[[Flow_Rate_Checker::last_mode,now]]
                                                  and
                                                  (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s
                                                  + 0)) =
                                                  realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                                                  and (forall s~Nat are
                                                        s < valNat(0)
                                                            implies
                                                 (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s
                                                            + 0)) <
                                                    realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                            - realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
                                                            and not ((forall s~Nat are
                                                                  s < (valNat(0) + 1)
                                                                      implies
                                                            ((I[[Flow_Rate_Checker::MODE,now]])^(-(s
                                                                      + 0)) =
                                                               I[[Flow_Rate_Checker::last_mode,now]]
                                                                      and
                                                  (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s
                                                                      + 0)) =
                                                  realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                                                                      and (forall s~Nat are
                                                                            s < (valNat(0) + 1)
                                                                                implies
                                                 (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s
                                                                                + 0)) <
                                                    realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                                                - realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
                                                                                and
                                                     valNat(I[[Flow_Rate_Checker::num_settled,now]])
                                                                                > 0 and CURRENT() >>
``` -/
theorem «too_much.3.1» : holds (cond% << too_much_3_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(0) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s < valNat(0)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(0) + 1) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s < (valNat(0) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have suc : ∀ {x : Set Item}, SFS.IntLe 0 x → valNat (x + 1) = valNat x + 1 := by
    intro x h
    obtain ⟨k, rfl⟩ := nat h
    exact (congrArg valNat (ofInt_add k 1)).trans ((valNat_ofInt _).trans
      ((show ((k : ℤ) + 1).toNat = k + 1 by omega).trans
        (congrArg (· + 1) ((valNat_ofInt k).trans (Int.toNat_natCast k)).symm)))
  -- a run of n samples up to the last, and no longer, is with this one a run of n + 1, no longer
  have up : ∀ (p : ℕ → Prop) (n : ℕ), (∀ s, s < n → p (s + 1)) → p 0 → ∀ s, s < n + 1 → p s := by
    intro p n h h0 s hs
    rcases s with _ | s
    · exact h0
    · exact h s (by omega)
  have dn : ∀ (p : ℕ → Prop) (n : ℕ), (∀ s, s < n + 1 + 1 → p s) → ∀ s, s < n + 1 → p (s + 1) :=
    fun p n h s hs => h (s + 1) (by omega)
  let same : ℕ → Prop := fun k =>
    Get F D (ago P now k) = Get F lm now ∧ realOf (Get F S (ago P now k)) = realOf (Get F ls now)
  let hi : ℕ → Prop := fun k =>
    realOf (Get F ls now) + realOf (Get Q ct now) < realOf (Get F M (ago P now k))
  let lo : ℕ → Prop := fun k =>
    realOf (Get F M (ago P now k)) < realOf (Get F ls now) - realOf (Get Q ct now)
  obtain ⟨hs, hp, hC, hO, hU, hG⟩ := hP
  have hct : (0 : ℝ) < realOf (Get Q ct now) := lt_of_lt_of_eq (by norm_num) hTol.symm
  have h0 : same 0 := ⟨hDf.symm.trans hC.1, (congrArg realOf hSf).symm.trans hC.2⟩
  have hz := valNat_ofInt 0
  refine ⟨⟨hs, hO, ⟨⟨?_, ?_⟩, ?_⟩⟩, hp, hC⟩
  · exact fun s h => absurd (lt_of_lt_of_eq h hz) (Nat.not_lt_zero s)
  · exact fun s h => absurd (lt_of_lt_of_eq h hz) (Nat.not_lt_zero s)
  · intro h
    have h1 := lt_of_eq_of_lt (congrArg realOf hMf) (h.2 0 (Nat.succ_pos _))
    exact absurd (hG : realOf (Get F ls now) + realOf (Get Q ct now) < realOf (Get F M now)) (not_lt.mpr (by change realOf (Get F M now) < realOf (Get F ls now) - realOf (Get Q ct now) at h1; linarith))

/-- Flow_Rate_Checker.i: <<P>> -> <<Q[num_settled := num_settled + 1]>> for assignment (Assignment, wp) in too_little.1

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::too_little.1
By: Assignment
P [4109] << (COUNTS(1) and CURRENT())
            and (realOf(I[[downstream_flow_rate::itm::value,now]]) <
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) - (1 / 7200000000)) >>
S [4202] ->
Q [4203] << ((forall s~Nat are
                s < valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1))
                    implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
                    I[[Flow_Rate_Checker::last_mode,now]]
                    and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
                    realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                    and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
                    or not (forall s~Nat are
                              s < (valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1)) + 1)
                                  implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
                                  I[[Flow_Rate_Checker::last_mode,now]]
                                  and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
                                  realOf(I[[Flow_Rate_Checker::last_setting,now]])))))
                                  and valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1)) > 0
                                  and CURRENT() and OVERS(1) and UNDERS(1)
                                  and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) <
                                  realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
                                realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                  >>
``` -/
theorem «too_little.1.1» : holds (cond% << too_little_1_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (realOf(I[[downstream_flow_rate::itm::value,now]]) < realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (1 / 7200000000)))
    implies
    (((forall s~Nat are s < valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1))
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1)) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1)) > 0
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) < realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have suc : ∀ {x : Set Item}, SFS.IntLe 0 x → valNat (x + 1) = valNat x + 1 := by
    intro x h
    obtain ⟨k, rfl⟩ := nat h
    exact (congrArg valNat (ofInt_add k 1)).trans ((valNat_ofInt _).trans
      ((show ((k : ℤ) + 1).toNat = k + 1 by omega).trans
        (congrArg (· + 1) ((valNat_ofInt k).trans (Int.toNat_natCast k)).symm)))
  -- a run of n samples up to the last, and no longer, is with this one a run of n + 1, no longer
  have up : ∀ (p : ℕ → Prop) (n : ℕ), (∀ s, s < n → p (s + 1)) → p 0 → ∀ s, s < n + 1 → p s := by
    intro p n h h0 s hs
    rcases s with _ | s
    · exact h0
    · exact h s (by omega)
  have dn : ∀ (p : ℕ → Prop) (n : ℕ), (∀ s, s < n + 1 + 1 → p s) → ∀ s, s < n + 1 → p (s + 1) :=
    fun p n h s hs => h (s + 1) (by omega)
  let same : ℕ → Prop := fun k =>
    Get F D (ago P now k) = Get F lm now ∧ realOf (Get F S (ago P now k)) = realOf (Get F ls now)
  let hi : ℕ → Prop := fun k =>
    realOf (Get F ls now) + realOf (Get Q ct now) < realOf (Get F M (ago P now k))
  let lo : ℕ → Prop := fun k =>
    realOf (Get F M (ago P now k)) < realOf (Get F ls now) - realOf (Get Q ct now)
  obtain ⟨⟨⟨⟨hs, hs'⟩, hO, hU⟩, hC⟩, hG⟩ := hP
  have h0 : same 0 := ⟨hDf.symm.trans hC.1, (congrArg realOf hSf).symm.trans hC.2⟩
  refine ⟨⟨?_, ?_⟩, ?_, hC, hO, hU, ?_⟩
  · intro s h
    exact up same _ hs h0 s (lt_of_lt_of_eq h (suc hi1))
  · refine hs'.imp id fun h h2 => h (dn same _ fun s h3 => h2 s (lt_of_lt_of_eq h3 ?_))
    exact congrArg (· + 1) (suc hi1).symm
  · exact lt_of_lt_of_eq (Nat.succ_pos _) (suc hi1).symm
  · exact lt_of_eq_of_lt (congrArg realOf hMp) (lt_of_lt_of_eq hG (congrArg (realOf (Get F ls now) - ·) hTol).symm)

/-- Flow_Rate_Checker.i: <<P>> -> <<Q[num_over := 0]>> for assignment (Assignment, wp) in too_little.2

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::too_little.2
By: Assignment
P [4203] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and OVERS(1) and UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) <
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
                realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) >>
S [4208] ->
Q [4209] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and (((forall s~Nat are
                         s < valNat(0) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
                             I[[Flow_Rate_Checker::last_mode,now]]
                             and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                             and (forall s~Nat are
                                    s < valNat(0) implies
                                        (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
                                        realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                              realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
                                        and not ((forall s~Nat are
                                              s < (valNat(0) + 1)
                                                  implies
                                                  ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
                                                  I[[Flow_Rate_Checker::last_mode,now]]
                                                  and
                                                  (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s
                                                  + 0)) =
                                                  realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                                                  and (forall s~Nat are
                                                        s < (valNat(0) + 1)
                                                            implies
                                                 (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s
                                                            + 0)) >
                                                    realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                            + realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
                                                            and UNDERS(1)
                                                            and
                                                        realOf(I[[Flow_Rate_Checker::MEASURED,now]])
                                                            < realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                            - realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                            >>
``` -/
theorem «too_little.2.1» : holds (cond% << too_little_2_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) < realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))
    implies
    (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and (((forall s~Nat are s < valNat(0) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s < valNat(0)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(0) + 1) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s < (valNat(0) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) < realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have suc : ∀ {x : Set Item}, SFS.IntLe 0 x → valNat (x + 1) = valNat x + 1 := by
    intro x h
    obtain ⟨k, rfl⟩ := nat h
    exact (congrArg valNat (ofInt_add k 1)).trans ((valNat_ofInt _).trans
      ((show ((k : ℤ) + 1).toNat = k + 1 by omega).trans
        (congrArg (· + 1) ((valNat_ofInt k).trans (Int.toNat_natCast k)).symm)))
  -- a run of n samples up to the last, and no longer, is with this one a run of n + 1, no longer
  have up : ∀ (p : ℕ → Prop) (n : ℕ), (∀ s, s < n → p (s + 1)) → p 0 → ∀ s, s < n + 1 → p s := by
    intro p n h h0 s hs
    rcases s with _ | s
    · exact h0
    · exact h s (by omega)
  have dn : ∀ (p : ℕ → Prop) (n : ℕ), (∀ s, s < n + 1 + 1 → p s) → ∀ s, s < n + 1 → p (s + 1) :=
    fun p n h s hs => h (s + 1) (by omega)
  let same : ℕ → Prop := fun k =>
    Get F D (ago P now k) = Get F lm now ∧ realOf (Get F S (ago P now k)) = realOf (Get F ls now)
  let hi : ℕ → Prop := fun k =>
    realOf (Get F ls now) + realOf (Get Q ct now) < realOf (Get F M (ago P now k))
  let lo : ℕ → Prop := fun k =>
    realOf (Get F M (ago P now k)) < realOf (Get F ls now) - realOf (Get Q ct now)
  obtain ⟨hs, hp, hC, hO, hU, hG⟩ := hP
  have hct : (0 : ℝ) < realOf (Get Q ct now) := lt_of_lt_of_eq (by norm_num) hTol.symm
  have h0 : same 0 := ⟨hDf.symm.trans hC.1, (congrArg realOf hSf).symm.trans hC.2⟩
  have hz := valNat_ofInt 0
  refine ⟨hs, hp, hC, ⟨⟨?_, ?_⟩, ?_⟩, hU, hG⟩
  · exact fun s h => absurd (lt_of_lt_of_eq h hz) (Nat.not_lt_zero s)
  · exact fun s h => absurd (lt_of_lt_of_eq h hz) (Nat.not_lt_zero s)
  · intro h
    have h1 := lt_of_lt_of_eq (h.2 0 (Nat.succ_pos _)) (congrArg realOf hMf).symm
    exact absurd (hG : realOf (Get F M now) < realOf (Get F ls now) - realOf (Get Q ct now)) (not_lt.mpr (by change realOf (Get F ls now) + realOf (Get Q ct now) < realOf (Get F M now) at h1; linarith))

/-- Flow_Rate_Checker.i: <<P>> -> <<Q[num_under := num_under + 1]>> for assignment (Assignment, wp) in too_little.3

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::too_little.3
By: Assignment
P [4209] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and OVERS(0) and UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) <
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
                realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) >>
S [4214] ->
Q [4111] << (SETTLED(0) and OVERS(0) and (((forall s~Nat are
                                              s < valNat((I[[Flow_Rate_Checker::num_under,now]] +
                                                  1))
                                                  implies
                                                  ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
                                                  I[[Flow_Rate_Checker::last_mode,now]]
                                                  and
                                                  (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s
                                                  + 0)) =
                                                  realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                                                  and (forall s~Nat are
                                                        s <
                                                       valNat((I[[Flow_Rate_Checker::num_under,now]]
                                                            + 1))
                                                            implies
                                                 (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s
                                                            + 0)) <
                                                    realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                            - realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
                                                            and not ((forall s~Nat are
                                                                  s <
                                                      (valNat((I[[Flow_Rate_Checker::num_under,now]]
                                                                      + 1)) + 1)
                                                                      implies
                                                            ((I[[Flow_Rate_Checker::MODE,now]])^(-(s
                                                                      + 0)) =
                                                               I[[Flow_Rate_Checker::last_mode,now]]
                                                                      and
                                                  (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s
                                                                      + 0)) =
                                                  realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                                                                      and (forall s~Nat are
                                                                            s <
                                                      (valNat((I[[Flow_Rate_Checker::num_under,now]]
                                                                                + 1)) + 1)
                                                                                implies
                                                 (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s
                                                                                + 0)) <
                                                    realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                                                - realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
                                                                                and
                                                     valNat(I[[Flow_Rate_Checker::num_settled,now]])
                                                                                > 0 and CURRENT() >>
``` -/
theorem «too_little.3.1» : holds (cond% << too_little_3_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) < realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat((I[[Flow_Rate_Checker::num_under,now]] + 1))
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat((I[[Flow_Rate_Checker::num_under,now]] + 1))
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat((I[[Flow_Rate_Checker::num_under,now]] + 1)) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat((I[[Flow_Rate_Checker::num_under,now]] + 1)) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have suc : ∀ {x : Set Item}, SFS.IntLe 0 x → valNat (x + 1) = valNat x + 1 := by
    intro x h
    obtain ⟨k, rfl⟩ := nat h
    exact (congrArg valNat (ofInt_add k 1)).trans ((valNat_ofInt _).trans
      ((show ((k : ℤ) + 1).toNat = k + 1 by omega).trans
        (congrArg (· + 1) ((valNat_ofInt k).trans (Int.toNat_natCast k)).symm)))
  -- a run of n samples up to the last, and no longer, is with this one a run of n + 1, no longer
  have up : ∀ (p : ℕ → Prop) (n : ℕ), (∀ s, s < n → p (s + 1)) → p 0 → ∀ s, s < n + 1 → p s := by
    intro p n h h0 s hs
    rcases s with _ | s
    · exact h0
    · exact h s (by omega)
  have dn : ∀ (p : ℕ → Prop) (n : ℕ), (∀ s, s < n + 1 + 1 → p s) → ∀ s, s < n + 1 → p (s + 1) :=
    fun p n h s hs => h (s + 1) (by omega)
  let same : ℕ → Prop := fun k =>
    Get F D (ago P now k) = Get F lm now ∧ realOf (Get F S (ago P now k)) = realOf (Get F ls now)
  let hi : ℕ → Prop := fun k =>
    realOf (Get F ls now) + realOf (Get Q ct now) < realOf (Get F M (ago P now k))
  let lo : ℕ → Prop := fun k =>
    realOf (Get F M (ago P now k)) < realOf (Get F ls now) - realOf (Get Q ct now)
  obtain ⟨hs, hp, hC, hO, hU, hG⟩ := hP
  have h0 : same 0 := ⟨hDf.symm.trans hC.1, (congrArg realOf hSf).symm.trans hC.2⟩
  have h1 : lo 0 := lt_of_eq_of_lt (congrArg realOf hMf).symm hG
  refine ⟨⟨hs, hO, ⟨⟨?_, ?_⟩, ?_⟩⟩, hp, hC⟩
  · intro s h
    exact up same _ hU.1.1 h0 s (lt_of_lt_of_eq h (suc hi3))
  · intro s h
    exact up lo _ hU.1.2 h1 s (lt_of_lt_of_eq h (suc hi3))
  · intro h
    have h3 := congrArg (· + 1) (suc hi3).symm
    exact hU.2 ⟨dn same _ fun s h2 => h.1 s (lt_of_lt_of_eq h2 h3),
      dn lo _ fun s h2 => h.2 s (lt_of_lt_of_eq h2 h3)⟩

/-- Flow_Rate_Checker.i: <<P>> -> <<Q[num_settled := num_settled + 1]>> for assignment (Assignment, wp) in in_tolerance.1

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::in_tolerance.1
By: Assignment
P [4109] << (COUNTS(1) and CURRENT())
            and ((realOf(I[[downstream_flow_rate::itm::value,now]]) <=
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) + (1 / 7200000000))
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) >=
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) - (1 / 7200000000))) >>
S [4227] ->
Q [4228] << ((forall s~Nat are
                s < valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1))
                    implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
                    I[[Flow_Rate_Checker::last_mode,now]]
                    and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
                    realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                    and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
                    or not (forall s~Nat are
                              s < (valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1)) + 1)
                                  implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
                                  I[[Flow_Rate_Checker::last_mode,now]]
                                  and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
                                  realOf(I[[Flow_Rate_Checker::last_setting,now]])))))
                                  and valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1)) > 0
                                  and CURRENT() and OVERS(1) and UNDERS(1)
                                  and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) >
                                  realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                               realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))
                                  and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) <
                                  realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
                               realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))
                                  >>
``` -/
theorem «in_tolerance.1.1» : holds (cond% << in_tolerance_1_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and ((realOf(I[[downstream_flow_rate::itm::value,now]]) <= realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (1 / 7200000000)) and (realOf(I[[downstream_flow_rate::itm::value,now]]) >=
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) - (1 / 7200000000))))
    implies
    (((forall s~Nat are s < valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1))
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1)) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and valNat((I[[Flow_Rate_Checker::num_settled,now]] + 1)) > 0
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))
      and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) < realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have suc : ∀ {x : Set Item}, SFS.IntLe 0 x → valNat (x + 1) = valNat x + 1 := by
    intro x h
    obtain ⟨k, rfl⟩ := nat h
    exact (congrArg valNat (ofInt_add k 1)).trans ((valNat_ofInt _).trans
      ((show ((k : ℤ) + 1).toNat = k + 1 by omega).trans
        (congrArg (· + 1) ((valNat_ofInt k).trans (Int.toNat_natCast k)).symm)))
  -- a run of n samples up to the last, and no longer, is with this one a run of n + 1, no longer
  have up : ∀ (p : ℕ → Prop) (n : ℕ), (∀ s, s < n → p (s + 1)) → p 0 → ∀ s, s < n + 1 → p s := by
    intro p n h h0 s hs
    rcases s with _ | s
    · exact h0
    · exact h s (by omega)
  have dn : ∀ (p : ℕ → Prop) (n : ℕ), (∀ s, s < n + 1 + 1 → p s) → ∀ s, s < n + 1 → p (s + 1) :=
    fun p n h s hs => h (s + 1) (by omega)
  let same : ℕ → Prop := fun k =>
    Get F D (ago P now k) = Get F lm now ∧ realOf (Get F S (ago P now k)) = realOf (Get F ls now)
  let hi : ℕ → Prop := fun k =>
    realOf (Get F ls now) + realOf (Get Q ct now) < realOf (Get F M (ago P now k))
  let lo : ℕ → Prop := fun k =>
    realOf (Get F M (ago P now k)) < realOf (Get F ls now) - realOf (Get Q ct now)
  obtain ⟨⟨⟨⟨hs, hs'⟩, hO, hU⟩, hC⟩, hG⟩ := hP
  have h0 : same 0 := ⟨hDf.symm.trans hC.1, (congrArg realOf hSf).symm.trans hC.2⟩
  refine ⟨⟨?_, ?_⟩, ?_, hC, hO, hU, ?_⟩
  · intro s h
    exact up same _ hs h0 s (lt_of_lt_of_eq h (suc hi1))
  · refine hs'.imp id fun h h2 => h (dn same _ fun s h3 => h2 s (lt_of_lt_of_eq h3 ?_))
    exact congrArg (· + 1) (suc hi1).symm
  · exact lt_of_lt_of_eq (Nat.succ_pos _) (suc hi1).symm
  · refine ⟨not_lt.mpr ?_, not_lt.mpr ?_⟩
    · exact le_of_eq_of_le (congrArg realOf hMp) (le_of_le_of_eq hG.1 (congrArg (realOf (Get F ls now) + ·) hTol).symm)
    · exact le_of_eq_of_le (congrArg (realOf (Get F ls now) - ·) hTol) (le_of_le_of_eq hG.2 (congrArg realOf hMp).symm)

/-- Flow_Rate_Checker.i: <<P>> -> <<Q[num_over := 0]>> for assignment (Assignment, wp) in in_tolerance.2

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::in_tolerance.2
By: Assignment
P [4228] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and OVERS(1) and UNDERS(1) and not
                (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))
                and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) <
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
                realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])) >>
S [4236] ->
Q [4237] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and (((forall s~Nat are
                         s < valNat(0) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
                             I[[Flow_Rate_Checker::last_mode,now]]
                             and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
                             realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                             and (forall s~Nat are
                                    s < valNat(0) implies
                                        (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
                                        realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                              realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
                                        and not ((forall s~Nat are
                                              s < (valNat(0) + 1)
                                                  implies
                                                  ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
                                                  I[[Flow_Rate_Checker::last_mode,now]]
                                                  and
                                                  (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s
                                                  + 0)) =
                                                  realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                                                  and (forall s~Nat are
                                                        s < (valNat(0) + 1)
                                                            implies
                                                 (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s
                                                            + 0)) >
                                                    realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                            + realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
                                                            and UNDERS(1)
                                                            and not
                                                       (realOf(I[[Flow_Rate_Checker::MEASURED,now]])
                                                            > realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                            + realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))
                                                            and not
                                                       (realOf(I[[Flow_Rate_Checker::MEASURED,now]])
                                                            < realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                            - realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))
                                                            >>
``` -/
theorem «in_tolerance.2.1» : holds (cond% << in_tolerance_2_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))
      and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) < realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
    implies
    (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and (((forall s~Nat are s < valNat(0) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s < valNat(0)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(0) + 1) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s < (valNat(0) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))
      and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) < realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have suc : ∀ {x : Set Item}, SFS.IntLe 0 x → valNat (x + 1) = valNat x + 1 := by
    intro x h
    obtain ⟨k, rfl⟩ := nat h
    exact (congrArg valNat (ofInt_add k 1)).trans ((valNat_ofInt _).trans
      ((show ((k : ℤ) + 1).toNat = k + 1 by omega).trans
        (congrArg (· + 1) ((valNat_ofInt k).trans (Int.toNat_natCast k)).symm)))
  -- a run of n samples up to the last, and no longer, is with this one a run of n + 1, no longer
  have up : ∀ (p : ℕ → Prop) (n : ℕ), (∀ s, s < n → p (s + 1)) → p 0 → ∀ s, s < n + 1 → p s := by
    intro p n h h0 s hs
    rcases s with _ | s
    · exact h0
    · exact h s (by omega)
  have dn : ∀ (p : ℕ → Prop) (n : ℕ), (∀ s, s < n + 1 + 1 → p s) → ∀ s, s < n + 1 → p (s + 1) :=
    fun p n h s hs => h (s + 1) (by omega)
  let same : ℕ → Prop := fun k =>
    Get F D (ago P now k) = Get F lm now ∧ realOf (Get F S (ago P now k)) = realOf (Get F ls now)
  let hi : ℕ → Prop := fun k =>
    realOf (Get F ls now) + realOf (Get Q ct now) < realOf (Get F M (ago P now k))
  let lo : ℕ → Prop := fun k =>
    realOf (Get F M (ago P now k)) < realOf (Get F ls now) - realOf (Get Q ct now)
  obtain ⟨hs, hp, hC, hO, hU, hG⟩ := hP
  have h0 : same 0 := ⟨hDf.symm.trans hC.1, (congrArg realOf hSf).symm.trans hC.2⟩
  have hz := valNat_ofInt 0
  refine ⟨hs, hp, hC, ⟨⟨?_, ?_⟩, ?_⟩, hU, hG⟩
  · exact fun s h => absurd (lt_of_lt_of_eq h hz) (Nat.not_lt_zero s)
  · exact fun s h => absurd (lt_of_lt_of_eq h hz) (Nat.not_lt_zero s)
  · intro h
    have h1 := lt_of_lt_of_eq (h.2 0 (Nat.succ_pos _)) (congrArg realOf hMf).symm
    exact hG.1 h1

/-- Flow_Rate_Checker.i: <<P>> -> <<Q[num_under := 0]>> for assignment (Assignment, wp) in in_tolerance.3

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::in_tolerance.3
By: Assignment
P [4237] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and OVERS(0) and UNDERS(1) and not
                (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))
                and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) <
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
                realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])) >>
S [4245] ->
Q [4111] << (SETTLED(0) and OVERS(0) and (((forall s~Nat are
                                              s < valNat(0)
                                                  implies
                                                  ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
                                                  I[[Flow_Rate_Checker::last_mode,now]]
                                                  and
                                                  (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s
                                                  + 0)) =
                                                  realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                                                  and (forall s~Nat are
                                                        s < valNat(0)
                                                            implies
                                                 (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s
                                                            + 0)) <
                                                    realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                            - realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
                                                            and not ((forall s~Nat are
                                                                  s < (valNat(0) + 1)
                                                                      implies
                                                            ((I[[Flow_Rate_Checker::MODE,now]])^(-(s
                                                                      + 0)) =
                                                               I[[Flow_Rate_Checker::last_mode,now]]
                                                                      and
                                                  (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s
                                                                      + 0)) =
                                                  realOf(I[[Flow_Rate_Checker::last_setting,now]])))
                                                                      and (forall s~Nat are
                                                                            s < (valNat(0) + 1)
                                                                                implies
                                                 (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s
                                                                                + 0)) <
                                                    realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                                                - realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
                                                                                and
                                                     valNat(I[[Flow_Rate_Checker::num_settled,now]])
                                                                                > 0 and CURRENT() >>
``` -/
theorem «in_tolerance.3.1» : holds (cond% << in_tolerance_3_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_over,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))
      and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) < realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(0) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s < valNat(0)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(0) + 1) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s < (valNat(0) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have suc : ∀ {x : Set Item}, SFS.IntLe 0 x → valNat (x + 1) = valNat x + 1 := by
    intro x h
    obtain ⟨k, rfl⟩ := nat h
    exact (congrArg valNat (ofInt_add k 1)).trans ((valNat_ofInt _).trans
      ((show ((k : ℤ) + 1).toNat = k + 1 by omega).trans
        (congrArg (· + 1) ((valNat_ofInt k).trans (Int.toNat_natCast k)).symm)))
  -- a run of n samples up to the last, and no longer, is with this one a run of n + 1, no longer
  have up : ∀ (p : ℕ → Prop) (n : ℕ), (∀ s, s < n → p (s + 1)) → p 0 → ∀ s, s < n + 1 → p s := by
    intro p n h h0 s hs
    rcases s with _ | s
    · exact h0
    · exact h s (by omega)
  have dn : ∀ (p : ℕ → Prop) (n : ℕ), (∀ s, s < n + 1 + 1 → p s) → ∀ s, s < n + 1 → p (s + 1) :=
    fun p n h s hs => h (s + 1) (by omega)
  let same : ℕ → Prop := fun k =>
    Get F D (ago P now k) = Get F lm now ∧ realOf (Get F S (ago P now k)) = realOf (Get F ls now)
  let hi : ℕ → Prop := fun k =>
    realOf (Get F ls now) + realOf (Get Q ct now) < realOf (Get F M (ago P now k))
  let lo : ℕ → Prop := fun k =>
    realOf (Get F M (ago P now k)) < realOf (Get F ls now) - realOf (Get Q ct now)
  obtain ⟨hs, hp, hC, hO, hU, hG⟩ := hP
  have h0 : same 0 := ⟨hDf.symm.trans hC.1, (congrArg realOf hSf).symm.trans hC.2⟩
  have hz := valNat_ofInt 0
  refine ⟨⟨hs, hO, ⟨⟨?_, ?_⟩, ?_⟩⟩, hp, hC⟩
  · exact fun s h => absurd (lt_of_lt_of_eq h hz) (Nat.not_lt_zero s)
  · exact fun s h => absurd (lt_of_lt_of_eq h hz) (Nat.not_lt_zero s)
  · intro h
    have h1 := lt_of_eq_of_lt (congrArg realOf hMf) (h.2 0 (Nat.succ_pos _))
    exact hG.2 h1

/-- Flow_Rate_Checker.i: <<M(judge) and x>> -> <<M(judge_basal)>> for is_basal: judge-[x]->judge_basal{}

`P implies Q` at every instant `now`.

```
P [4111] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT())
            and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal) >>
S [4250] ->
Q [4114] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal >>
``` -/
theorem is_basal : holds (cond% << is_basal :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1.1, hP.1.2.1, hP.1.2.2, hP.2⟩

/-- Flow_Rate_Checker.i: <<M(judge) and x>> -> <<M(judge_bolus)>> for is_bolus: judge-[x]->judge_bolus{}

`P implies Q` at every instant `now`.

```
P [4111] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT())
            and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus) >>
S [4255] ->
Q [4118] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus >>
``` -/
theorem is_bolus : holds (cond% << is_bolus :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1.1, hP.1.2.1, hP.1.2.2, hP.2⟩

/-- Flow_Rate_Checker.i: <<M(judge) and x>> -> <<M(judge_square_bolus)>> for is_square_bolus: judge-[x]->judge_square_bolus{}

`P implies Q` at every instant `now`.

```
P [4111] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT())
            and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus) >>
S [4260] ->
Q [4122] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus >>
``` -/
theorem is_square_bolus : holds (cond% << is_square_bolus :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1.1, hP.1.2.1, hP.1.2.2, hP.2⟩

/-- Flow_Rate_Checker.i: <<M(judge) and x>> -> <<M(no_fault)>> for unchecked: judge-[x]->no_fault{}

`P implies Q` at every instant `now`.

```
P [4111] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT())
            and (((not (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal))
                and (not (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)))
                and (not (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus))) >>
S [4265] ->
Q [4126] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and NO_FAULT() >>
``` -/
theorem unchecked : holds (cond% << unchecked :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (((not (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal))
      and (not (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)))
      and (not (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus))))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (not (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  obtain ⟨⟨hC, hp, -⟩, ⟨h1, h2⟩, h3⟩ := hP
  exact ⟨hC, hp, fun h => h1 (hBO.mp h).1, fun h => h1 (hBU.mp h).1, fun h => h2 (hPO.mp h).1,
    fun h => h2 (hPU.mp h).1, fun h => h3 (hCO.mp h).1, fun h => h3 (hCU.mp h).1⟩

/-- Flow_Rate_Checker.i: <<P>> -> <<M(basal_overinfusion)>> for output on event port basal_overinfusion (SendEventPort) in basal_over.1

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::basal_over.1
By: SendEventPort
P [4114] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)
            and ((I[[Flow_Rate_Checker::num_over,now]] > 60000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (I[[Flow_Rate_Checker::num_over,now]] > 0))
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))) >>
S [4279] ->
Q [3929] << I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true >>
``` -/
theorem «basal_over.1.1» : holds (cond% << basal_over_1_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)
      and ((I[[Flow_Rate_Checker::num_over,now]] > 60000 + 1) or
      (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (I[[Flow_Rate_Checker::num_over,now]] > 0))
      and (realOf(I[[downstream_flow_rate::itm::value,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))))
    implies
    (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true)) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have gt : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLt (ofInt n) x → n < valNat x := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLt_ofInt.mp h1
    omega
  have le : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLe x (ofInt n) → valNat x ≤ n := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLe_ofInt.mp h1
    omega
  have hN : valNat _ = 60000 := (congrArg valNat hNb).trans (valNat_ofInt 60000)
  have hNS : valNat (Get Q ns now) = 200 := (congrArg valNat hNs).trans (valNat_ofInt 200)
  have hF : valNat (Get Q ff now) = 2 := (congrArg valNat hFf).trans (valNat_ofInt 2)
  have hF2 : ((valNat (Get Q ff now) : ℕ) : ℝ) = 2 := by rw [hF]; norm_num
  have hM0 := congrArg realOf hMf
  have hMP := congrArg realOf hMp
  have hbig : ((60000 : Set Item) + 1) = ofInt (60001 : ℕ) := (ofInt_add 60000 1).trans (congrArg ofInt (by norm_num))
  obtain ⟨⟨⟨hs, hO, -⟩, -, -, hm⟩, hG⟩ := hP
  refine hBO.mpr ⟨hm, ?_⟩
  rcases hG with h | ⟨⟨h1, h2⟩, h3⟩
  · -- over tolerance in each of more than 60001 samples
    have h4 := gt hi2 (hbig ▸ h)
    exact Or.inl ⟨fun s hs => hO.1.1 s (lt_of_lt_of_le hs (by rw [hN]; omega)),
      fun s hs => hO.1.2 s (lt_of_lt_of_le hs (by rw [hN]; omega))⟩
  · -- in free flow
    have h4 := gt (n := 200) hi1 h1
    refine Or.inr ⟨fun s h => hs.1 s (lt_of_lt_of_le h (by rw [hNS]; omega)), hO.1.2 0 (gt (n := 0) hi2 h2), ?_⟩
    refine lt_of_eq_of_lt (congrArg (realOf (Get F ls now) * ·) hF2) ?_
    exact lt_of_lt_of_eq h3 (hMP.symm.trans hM0)

/-- Flow_Rate_Checker.i: <<P and basal_overinfusion@now and Occurs(basal_overinfusion,now)>> -> <<Q>> for output on event port basal_overinfusion (SendEventPort) in basal_over.1

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::basal_over.1
By: SendEventPort
P [4114] << ((COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)
                and ((I[[Flow_Rate_Checker::num_over,now]] > 60000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (I[[Flow_Rate_Checker::num_over,now]] > 0))
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))))
            and basal_overinfusion@now
            and Occurs(basal_overinfusion,now) >>
S [4279] ->
Q [4103] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
``` -/
theorem «basal_over.1.2» : holds (cond% << basal_over_1_2 : basal_overinfusion~Occurrence :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    (((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)
      and ((I[[Flow_Rate_Checker::num_over,now]] > 60000 + 1) or
      (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (I[[Flow_Rate_Checker::num_over,now]] > 0))
      and (realOf(I[[downstream_flow_rate::itm::value,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))))
      and basal_overinfusion@now and Occurs(basal_overinfusion,now))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1.1.1, hP.1.1.2.1⟩

/-- Flow_Rate_Checker.i: <<P>> -> <<M(basal_underinfusion)>> for output on event port basal_underinfusion (SendEventPort) in basal_under.1

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::basal_under.1
By: SendEventPort
P [4114] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)
            and ((I[[Flow_Rate_Checker::num_under,now]] > 60000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) <= 0))
                and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) >
                0))) >>
S [4293] ->
Q [3941] << I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true >>
``` -/
theorem «basal_under.1.1» : holds (cond% << basal_under_1_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)
      and ((I[[Flow_Rate_Checker::num_under,now]] > 60000 + 1) or
      (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (realOf(I[[downstream_flow_rate::itm::value,now]]) -
      (1 / 36000000000) <= 0)) and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) > 0))))
    implies
    (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true)) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have gt : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLt (ofInt n) x → n < valNat x := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLt_ofInt.mp h1
    omega
  have le : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLe x (ofInt n) → valNat x ≤ n := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLe_ofInt.mp h1
    omega
  have hN : valNat _ = 60000 := (congrArg valNat hNb).trans (valNat_ofInt 60000)
  have hNS : valNat (Get Q ns now) = 200 := (congrArg valNat hNs).trans (valNat_ofInt 200)
  have hF : valNat (Get Q ff now) = 2 := (congrArg valNat hFf).trans (valNat_ofInt 2)
  have hF2 : ((valNat (Get Q ff now) : ℕ) : ℝ) = 2 := by rw [hF]; norm_num
  have hM0 := congrArg realOf hMf
  have hMP := congrArg realOf hMp
  have hbig : ((60000 : Set Item) + 1) = ofInt (60001 : ℕ) := (ofInt_add 60000 1).trans (congrArg ofInt (by norm_num))
  obtain ⟨⟨⟨hs, -, hU⟩, -, -, hm⟩, hG⟩ := hP
  refine hBU.mpr ⟨hm, ?_⟩
  rcases hG with h | ⟨⟨h1, h2⟩, h3⟩
  · -- under tolerance in each of more than 60001 samples
    have h4 := gt hi3 (hbig ▸ h)
    exact Or.inl ⟨fun s hs => hU.1.1 s (lt_of_lt_of_le hs (by rw [hN]; omega)),
      fun s hs => hU.1.2 s (lt_of_lt_of_le hs (by rw [hN]; omega))⟩
  · -- stopped
    have h4 := gt (n := 200) hi1 h1
    refine Or.inr ⟨fun s h => hs.1 s (lt_of_lt_of_le h (by rw [hNS]; omega)), ?_, ?_⟩
    · exact le_of_eq_of_le (hM0.symm.trans hMP)
        (le_of_le_of_eq (sub_nonpos.mp (le_of_le_of_eq h2 Nat.cast_zero)) hMt.symm)
    · exact lt_of_eq_of_lt (congrArg (· * (2 : ℝ)) hMt)
        (sub_pos.mp (lt_of_eq_of_lt Nat.cast_zero.symm h3))

/-- Flow_Rate_Checker.i: <<P and basal_underinfusion@now and Occurs(basal_underinfusion,now)>> -> <<Q>> for output on event port basal_underinfusion (SendEventPort) in basal_under.1

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::basal_under.1
By: SendEventPort
P [4114] << ((COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)
                and ((I[[Flow_Rate_Checker::num_under,now]] > 60000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) <= 0))
                and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) >
                0))))
            and basal_underinfusion@now
            and Occurs(basal_underinfusion,now) >>
S [4293] ->
Q [4103] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
``` -/
theorem «basal_under.1.2» : holds (cond% << basal_under_1_2 : basal_underinfusion~Occurrence :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    (((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)
      and ((I[[Flow_Rate_Checker::num_under,now]] > 60000 + 1) or
      (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (realOf(I[[downstream_flow_rate::itm::value,now]]) -
      (1 / 36000000000) <= 0)) and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) > 0))))
      and basal_underinfusion@now and Occurs(basal_underinfusion,now))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1.1.1, hP.1.1.2.1⟩

/-- Flow_Rate_Checker.i: <<M(judge_basal) and x>> -> <<M(no_fault)>> for basal_well: judge_basal-[x]->no_fault{}

`P implies Q` at every instant `now`.

```
P [4114] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)
            and (((I[[Flow_Rate_Checker::num_over,now]] <= 60000 + 1)
                and (I[[Flow_Rate_Checker::num_under,now]] <= 60000 + 1))
                and ((I[[Flow_Rate_Checker::num_settled,now]] <= 200)
                or (((I[[Flow_Rate_Checker::num_over,now]] = 0)
                or (realOf(I[[downstream_flow_rate::itm::value,now]]) <=
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))
                and ((realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) > 0)
                or (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) <=
                0))))) >>
S [4298] ->
Q [4126] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and NO_FAULT() >>
``` -/
theorem basal_well : holds (cond% << basal_well :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)
      and (((I[[Flow_Rate_Checker::num_over,now]] <= 60000 + 1)
      and (I[[Flow_Rate_Checker::num_under,now]] <= 60000 + 1))
      and ((I[[Flow_Rate_Checker::num_settled,now]] <= 200) or (((I[[Flow_Rate_Checker::num_over,now]] = 0)
      or (realOf(I[[downstream_flow_rate::itm::value,now]]) <= realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))
      and ((realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) > 0)
      or (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) <= 0))))))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (not (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have gt : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLt (ofInt n) x → n < valNat x := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLt_ofInt.mp h1
    omega
  have le : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLe x (ofInt n) → valNat x ≤ n := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLe_ofInt.mp h1
    omega
  have hN : valNat _ = 60000 := (congrArg valNat hNb).trans (valNat_ofInt 60000)
  have hNS : valNat (Get Q ns now) = 200 := (congrArg valNat hNs).trans (valNat_ofInt 200)
  have hF : valNat (Get Q ff now) = 2 := (congrArg valNat hFf).trans (valNat_ofInt 2)
  have hF2 : ((valNat (Get Q ff now) : ℕ) : ℝ) = 2 := by rw [hF]; norm_num
  have hM0 := congrArg realOf hMf
  have hMP := congrArg realOf hMp
  have hbig : ((60000 : Set Item) + 1) = ofInt (60001 : ℕ) := (ofInt_add 60000 1).trans (congrArg ofInt (by norm_num))
  obtain ⟨⟨⟨hs, hO, hU⟩, hp, -, hm⟩, ⟨h1, h2⟩, h3⟩ := hP
  have h1' := le hi2 (hbig ▸ h1)
  have h2' := le hi3 (hbig ▸ h2)
  -- the mode is not Off, so num_settled counts all the samples of this mode and setting
  have hs' := hs.2.resolve_left fun h => PO.enumItem_ne (by decide) (hm.symm.trans h)
  have hst : (∀ s, s < valNat (Get Q ns now) + 1 → _) → ¬ SFS.IntLe _ (200 : Set Item) :=
    fun h h4 => hs' fun s h5 => h s (lt_of_lt_of_le h5 (by
      have := le (n := 200) hi1 h4
      rw [hNS]; omega))
  have nO := fun h : _ = trueItem => (hBO.mp h).2.elim
    (fun h => hO.2 ⟨fun s hs => h.1 s (lt_of_lt_of_le hs (by rw [hN]; omega)),
      fun s hs => h.2 s (lt_of_lt_of_le hs (by rw [hN]; omega))⟩)
    (fun h => (h3.resolve_left (hst h.1)).1.elim
      (fun h4 => hO.2 (by
        have h5 := (congrArg valNat h4).trans (valNat_ofInt 0)
        refine ⟨fun s hs => ?_, fun s hs => ?_⟩ <;>
          obtain rfl : s = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq hs (congrArg (· + 1) h5))
        · exact h.1 0 (Nat.succ_pos _)
        · exact h.2.1))
      (fun h4 => (lt_irrefl _ (lt_of_lt_of_le (lt_of_eq_of_lt
          (congrArg (realOf (Get F ls now) * ·) hF2).symm
          (lt_of_lt_of_eq h.2.2 (hM0.symm.trans hMP))) h4)).elim))
  have nU := fun h : _ = trueItem => (hBU.mp h).2.elim
    (fun h => hU.2 ⟨fun s hs => h.1 s (lt_of_lt_of_le hs (by rw [hN]; omega)),
      fun s hs => h.2 s (lt_of_lt_of_le hs (by rw [hN]; omega))⟩)
    (fun h => (h3.resolve_left (hst h.1)).2.elim
      (fun h4 => (lt_irrefl _ (lt_of_lt_of_le
        (sub_pos.mp (lt_of_eq_of_lt Nat.cast_zero.symm h4))
        (le_of_eq_of_le (hMP.symm.trans hM0) (le_of_le_of_eq h.2.1 hMt)))).elim)
      (fun h4 => (lt_irrefl _ (lt_of_lt_of_le
        (lt_of_eq_of_lt (congrArg (· * (2 : ℝ)) hMt).symm h.2.2)
        (sub_nonpos.mp (le_of_le_of_eq h4 Nat.cast_zero)))).elim))
  exact ⟨⟨hs, hO, hU⟩, hp, nO, nU, fun h => PO.enumItem_ne (by decide) (hm.symm.trans (hPO.mp h).1),
    fun h => PO.enumItem_ne (by decide) (hm.symm.trans (hPU.mp h).1), fun h => PO.enumItem_ne (by decide) (hm.symm.trans (hCO.mp h).1), fun h => PO.enumItem_ne (by decide) (hm.symm.trans (hCU.mp h).1)⟩

/-- Flow_Rate_Checker.i: <<P>> -> <<M(bolus_overinfusion)>> for output on event port bolus_overinfusion (SendEventPort) in bolus_over.1

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::bolus_over.1
By: SendEventPort
P [4118] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)
            and ((I[[Flow_Rate_Checker::num_over,now]] > 2000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (I[[Flow_Rate_Checker::num_over,now]] > 0))
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))) >>
S [4317] ->
Q [3933] << I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true >>
``` -/
theorem «bolus_over.1.1» : holds (cond% << bolus_over_1_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)
      and ((I[[Flow_Rate_Checker::num_over,now]] > 2000 + 1) or
      (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (I[[Flow_Rate_Checker::num_over,now]] > 0))
      and (realOf(I[[downstream_flow_rate::itm::value,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))))
    implies
    (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have gt : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLt (ofInt n) x → n < valNat x := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLt_ofInt.mp h1
    omega
  have le : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLe x (ofInt n) → valNat x ≤ n := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLe_ofInt.mp h1
    omega
  have hN : valNat _ = 2000 := (congrArg valNat hNp).trans (valNat_ofInt 2000)
  have hNS : valNat (Get Q ns now) = 200 := (congrArg valNat hNs).trans (valNat_ofInt 200)
  have hF : valNat (Get Q ff now) = 2 := (congrArg valNat hFf).trans (valNat_ofInt 2)
  have hF2 : ((valNat (Get Q ff now) : ℕ) : ℝ) = 2 := by rw [hF]; norm_num
  have hM0 := congrArg realOf hMf
  have hMP := congrArg realOf hMp
  have hbig : ((2000 : Set Item) + 1) = ofInt (2001 : ℕ) := (ofInt_add 2000 1).trans (congrArg ofInt (by norm_num))
  obtain ⟨⟨⟨hs, hO, -⟩, -, -, hm⟩, hG⟩ := hP
  refine hPO.mpr ⟨hm, ?_⟩
  rcases hG with h | ⟨⟨h1, h2⟩, h3⟩
  · -- over tolerance in each of more than 2001 samples
    have h4 := gt hi2 (hbig ▸ h)
    exact Or.inl ⟨fun s hs => hO.1.1 s (lt_of_lt_of_le hs (by rw [hN]; omega)),
      fun s hs => hO.1.2 s (lt_of_lt_of_le hs (by rw [hN]; omega))⟩
  · -- in free flow
    have h4 := gt (n := 200) hi1 h1
    refine Or.inr ⟨fun s h => hs.1 s (lt_of_lt_of_le h (by rw [hNS]; omega)), hO.1.2 0 (gt (n := 0) hi2 h2), ?_⟩
    refine lt_of_eq_of_lt (congrArg (realOf (Get F ls now) * ·) hF2) ?_
    exact lt_of_lt_of_eq h3 (hMP.symm.trans hM0)

/-- Flow_Rate_Checker.i: <<P and bolus_overinfusion@now and Occurs(bolus_overinfusion,now)>> -> <<Q>> for output on event port bolus_overinfusion (SendEventPort) in bolus_over.1

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::bolus_over.1
By: SendEventPort
P [4118] << ((COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)
                and ((I[[Flow_Rate_Checker::num_over,now]] > 2000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (I[[Flow_Rate_Checker::num_over,now]] > 0))
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))))
            and bolus_overinfusion@now
            and Occurs(bolus_overinfusion,now) >>
S [4317] ->
Q [4103] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
``` -/
theorem «bolus_over.1.2» : holds (cond% << bolus_over_1_2 : bolus_overinfusion~Occurrence :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    (((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)
      and ((I[[Flow_Rate_Checker::num_over,now]] > 2000 + 1) or
      (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (I[[Flow_Rate_Checker::num_over,now]] > 0))
      and (realOf(I[[downstream_flow_rate::itm::value,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))))
      and bolus_overinfusion@now and Occurs(bolus_overinfusion,now))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1.1.1, hP.1.1.2.1⟩

/-- Flow_Rate_Checker.i: <<P>> -> <<M(bolus_underinfusion)>> for output on event port bolus_underinfusion (SendEventPort) in bolus_under.1

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::bolus_under.1
By: SendEventPort
P [4118] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)
            and ((I[[Flow_Rate_Checker::num_under,now]] > 2000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) <= 0))
                and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) >
                0))) >>
S [4331] ->
Q [3945] << I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true >>
``` -/
theorem «bolus_under.1.1» : holds (cond% << bolus_under_1_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)
      and ((I[[Flow_Rate_Checker::num_under,now]] > 2000 + 1) or
      (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (realOf(I[[downstream_flow_rate::itm::value,now]]) -
      (1 / 36000000000) <= 0)) and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) > 0))))
    implies
    (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true)) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have gt : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLt (ofInt n) x → n < valNat x := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLt_ofInt.mp h1
    omega
  have le : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLe x (ofInt n) → valNat x ≤ n := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLe_ofInt.mp h1
    omega
  have hN : valNat _ = 2000 := (congrArg valNat hNp).trans (valNat_ofInt 2000)
  have hNS : valNat (Get Q ns now) = 200 := (congrArg valNat hNs).trans (valNat_ofInt 200)
  have hF : valNat (Get Q ff now) = 2 := (congrArg valNat hFf).trans (valNat_ofInt 2)
  have hF2 : ((valNat (Get Q ff now) : ℕ) : ℝ) = 2 := by rw [hF]; norm_num
  have hM0 := congrArg realOf hMf
  have hMP := congrArg realOf hMp
  have hbig : ((2000 : Set Item) + 1) = ofInt (2001 : ℕ) := (ofInt_add 2000 1).trans (congrArg ofInt (by norm_num))
  obtain ⟨⟨⟨hs, -, hU⟩, -, -, hm⟩, hG⟩ := hP
  refine hPU.mpr ⟨hm, ?_⟩
  rcases hG with h | ⟨⟨h1, h2⟩, h3⟩
  · -- under tolerance in each of more than 2001 samples
    have h4 := gt hi3 (hbig ▸ h)
    exact Or.inl ⟨fun s hs => hU.1.1 s (lt_of_lt_of_le hs (by rw [hN]; omega)),
      fun s hs => hU.1.2 s (lt_of_lt_of_le hs (by rw [hN]; omega))⟩
  · -- stopped
    have h4 := gt (n := 200) hi1 h1
    refine Or.inr ⟨fun s h => hs.1 s (lt_of_lt_of_le h (by rw [hNS]; omega)), ?_, ?_⟩
    · exact le_of_eq_of_le (hM0.symm.trans hMP)
        (le_of_le_of_eq (sub_nonpos.mp (le_of_le_of_eq h2 Nat.cast_zero)) hMt.symm)
    · exact lt_of_eq_of_lt (congrArg (· * (2 : ℝ)) hMt)
        (sub_pos.mp (lt_of_eq_of_lt Nat.cast_zero.symm h3))

/-- Flow_Rate_Checker.i: <<P and bolus_underinfusion@now and Occurs(bolus_underinfusion,now)>> -> <<Q>> for output on event port bolus_underinfusion (SendEventPort) in bolus_under.1

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::bolus_under.1
By: SendEventPort
P [4118] << ((COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)
                and ((I[[Flow_Rate_Checker::num_under,now]] > 2000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) <= 0))
                and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) >
                0))))
            and bolus_underinfusion@now
            and Occurs(bolus_underinfusion,now) >>
S [4331] ->
Q [4103] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
``` -/
theorem «bolus_under.1.2» : holds (cond% << bolus_under_1_2 : bolus_underinfusion~Occurrence :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    (((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)
      and ((I[[Flow_Rate_Checker::num_under,now]] > 2000 + 1) or
      (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (realOf(I[[downstream_flow_rate::itm::value,now]]) -
      (1 / 36000000000) <= 0)) and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) > 0))))
      and bolus_underinfusion@now and Occurs(bolus_underinfusion,now))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1.1.1, hP.1.1.2.1⟩

/-- Flow_Rate_Checker.i: <<M(judge_bolus) and x>> -> <<M(no_fault)>> for bolus_well: judge_bolus-[x]->no_fault{}

`P implies Q` at every instant `now`.

```
P [4118] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)
            and (((I[[Flow_Rate_Checker::num_over,now]] <= 2000 + 1)
                and (I[[Flow_Rate_Checker::num_under,now]] <= 2000 + 1))
                and ((I[[Flow_Rate_Checker::num_settled,now]] <= 200)
                or (((I[[Flow_Rate_Checker::num_over,now]] = 0)
                or (realOf(I[[downstream_flow_rate::itm::value,now]]) <=
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))
                and ((realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) > 0)
                or (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) <=
                0))))) >>
S [4336] ->
Q [4126] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and NO_FAULT() >>
``` -/
theorem bolus_well : holds (cond% << bolus_well :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)
      and (((I[[Flow_Rate_Checker::num_over,now]] <= 2000 + 1) and (I[[Flow_Rate_Checker::num_under,now]] <= 2000 + 1))
      and ((I[[Flow_Rate_Checker::num_settled,now]] <= 200) or (((I[[Flow_Rate_Checker::num_over,now]] = 0)
      or (realOf(I[[downstream_flow_rate::itm::value,now]]) <= realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))
      and ((realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) > 0)
      or (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) <= 0))))))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (not (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have gt : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLt (ofInt n) x → n < valNat x := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLt_ofInt.mp h1
    omega
  have le : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLe x (ofInt n) → valNat x ≤ n := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLe_ofInt.mp h1
    omega
  have hN : valNat _ = 2000 := (congrArg valNat hNp).trans (valNat_ofInt 2000)
  have hNS : valNat (Get Q ns now) = 200 := (congrArg valNat hNs).trans (valNat_ofInt 200)
  have hF : valNat (Get Q ff now) = 2 := (congrArg valNat hFf).trans (valNat_ofInt 2)
  have hF2 : ((valNat (Get Q ff now) : ℕ) : ℝ) = 2 := by rw [hF]; norm_num
  have hM0 := congrArg realOf hMf
  have hMP := congrArg realOf hMp
  have hbig : ((2000 : Set Item) + 1) = ofInt (2001 : ℕ) := (ofInt_add 2000 1).trans (congrArg ofInt (by norm_num))
  obtain ⟨⟨⟨hs, hO, hU⟩, hp, -, hm⟩, ⟨h1, h2⟩, h3⟩ := hP
  have h1' := le hi2 (hbig ▸ h1)
  have h2' := le hi3 (hbig ▸ h2)
  -- the mode is not Off, so num_settled counts all the samples of this mode and setting
  have hs' := hs.2.resolve_left fun h => PO.enumItem_ne (by decide) (hm.symm.trans h)
  have hst : (∀ s, s < valNat (Get Q ns now) + 1 → _) → ¬ SFS.IntLe _ (200 : Set Item) :=
    fun h h4 => hs' fun s h5 => h s (lt_of_lt_of_le h5 (by
      have := le (n := 200) hi1 h4
      rw [hNS]; omega))
  have nO := fun h : _ = trueItem => (hPO.mp h).2.elim
    (fun h => hO.2 ⟨fun s hs => h.1 s (lt_of_lt_of_le hs (by rw [hN]; omega)),
      fun s hs => h.2 s (lt_of_lt_of_le hs (by rw [hN]; omega))⟩)
    (fun h => (h3.resolve_left (hst h.1)).1.elim
      (fun h4 => hO.2 (by
        have h5 := (congrArg valNat h4).trans (valNat_ofInt 0)
        refine ⟨fun s hs => ?_, fun s hs => ?_⟩ <;>
          obtain rfl : s = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq hs (congrArg (· + 1) h5))
        · exact h.1 0 (Nat.succ_pos _)
        · exact h.2.1))
      (fun h4 => (lt_irrefl _ (lt_of_lt_of_le (lt_of_eq_of_lt
          (congrArg (realOf (Get F ls now) * ·) hF2).symm
          (lt_of_lt_of_eq h.2.2 (hM0.symm.trans hMP))) h4)).elim))
  have nU := fun h : _ = trueItem => (hPU.mp h).2.elim
    (fun h => hU.2 ⟨fun s hs => h.1 s (lt_of_lt_of_le hs (by rw [hN]; omega)),
      fun s hs => h.2 s (lt_of_lt_of_le hs (by rw [hN]; omega))⟩)
    (fun h => (h3.resolve_left (hst h.1)).2.elim
      (fun h4 => (lt_irrefl _ (lt_of_lt_of_le
        (sub_pos.mp (lt_of_eq_of_lt Nat.cast_zero.symm h4))
        (le_of_eq_of_le (hMP.symm.trans hM0) (le_of_le_of_eq h.2.1 hMt)))).elim)
      (fun h4 => (lt_irrefl _ (lt_of_lt_of_le
        (lt_of_eq_of_lt (congrArg (· * (2 : ℝ)) hMt).symm h.2.2)
        (sub_nonpos.mp (le_of_le_of_eq h4 Nat.cast_zero)))).elim))
  exact ⟨⟨hs, hO, hU⟩, hp, fun h => PO.enumItem_ne (by decide) (hm.symm.trans (hBO.mp h).1), fun h => PO.enumItem_ne (by decide) (hm.symm.trans (hBU.mp h).1), nO,
    nU, fun h => PO.enumItem_ne (by decide) (hm.symm.trans (hCO.mp h).1), fun h => PO.enumItem_ne (by decide) (hm.symm.trans (hCU.mp h).1)⟩

/-- Flow_Rate_Checker.i: <<P>> -> <<M(square_bolus_overinfusion)>> for output on event port square_bolus_overinfusion (SendEventPort) in square_bolus_over.1

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::square_bolus_over.1
By: SendEventPort
P [4122] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus)
            and ((I[[Flow_Rate_Checker::num_over,now]] > 12000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (I[[Flow_Rate_Checker::num_over,now]] > 0))
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))) >>
S [4355] ->
Q [3937] << I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true >>
``` -/
theorem «square_bolus_over.1.1» : holds (cond% << square_bolus_over_1_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus)
      and ((I[[Flow_Rate_Checker::num_over,now]] > 12000 + 1) or
      (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (I[[Flow_Rate_Checker::num_over,now]] > 0))
      and (realOf(I[[downstream_flow_rate::itm::value,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))))
    implies
    (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have gt : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLt (ofInt n) x → n < valNat x := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLt_ofInt.mp h1
    omega
  have le : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLe x (ofInt n) → valNat x ≤ n := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLe_ofInt.mp h1
    omega
  have hN : valNat _ = 12000 := (congrArg valNat hNc).trans (valNat_ofInt 12000)
  have hNS : valNat (Get Q ns now) = 200 := (congrArg valNat hNs).trans (valNat_ofInt 200)
  have hF : valNat (Get Q ff now) = 2 := (congrArg valNat hFf).trans (valNat_ofInt 2)
  have hF2 : ((valNat (Get Q ff now) : ℕ) : ℝ) = 2 := by rw [hF]; norm_num
  have hM0 := congrArg realOf hMf
  have hMP := congrArg realOf hMp
  have hbig : ((12000 : Set Item) + 1) = ofInt (12001 : ℕ) := (ofInt_add 12000 1).trans (congrArg ofInt (by norm_num))
  obtain ⟨⟨⟨hs, hO, -⟩, -, -, hm⟩, hG⟩ := hP
  refine hCO.mpr ⟨hm, ?_⟩
  rcases hG with h | ⟨⟨h1, h2⟩, h3⟩
  · -- over tolerance in each of more than 12001 samples
    have h4 := gt hi2 (hbig ▸ h)
    exact Or.inl ⟨fun s hs => hO.1.1 s (lt_of_lt_of_le hs (by rw [hN]; omega)),
      fun s hs => hO.1.2 s (lt_of_lt_of_le hs (by rw [hN]; omega))⟩
  · -- in free flow
    have h4 := gt (n := 200) hi1 h1
    refine Or.inr ⟨fun s h => hs.1 s (lt_of_lt_of_le h (by rw [hNS]; omega)), hO.1.2 0 (gt (n := 0) hi2 h2), ?_⟩
    refine lt_of_eq_of_lt (congrArg (realOf (Get F ls now) * ·) hF2) ?_
    exact lt_of_lt_of_eq h3 (hMP.symm.trans hM0)

/-- Flow_Rate_Checker.i: <<P and square_bolus_overinfusion@now and Occurs(square_bolus_overinfusion,now)>> -> <<Q>> for output on event port square_bolus_overinfusion (SendEventPort) in square_bolus_over.1

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::square_bolus_over.1
By: SendEventPort
P [4122] << ((COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus)
                and ((I[[Flow_Rate_Checker::num_over,now]] > 12000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (I[[Flow_Rate_Checker::num_over,now]] > 0))
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))))
            and square_bolus_overinfusion@now
            and Occurs(square_bolus_overinfusion,now) >>
S [4355] ->
Q [4103] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
``` -/
theorem «square_bolus_over.1.2» : holds (cond% << square_bolus_over_1_2 : square_bolus_overinfusion~Occurrence :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    (((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus)
      and ((I[[Flow_Rate_Checker::num_over,now]] > 12000 + 1) or
      (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (I[[Flow_Rate_Checker::num_over,now]] > 0))
      and (realOf(I[[downstream_flow_rate::itm::value,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))))
      and square_bolus_overinfusion@now and Occurs(square_bolus_overinfusion,now))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1.1.1, hP.1.1.2.1⟩

/-- Flow_Rate_Checker.i: <<P>> -> <<M(square_bolus_underinfusion)>> for output on event port square_bolus_underinfusion (SendEventPort) in square_bolus_under.1

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::square_bolus_under.1
By: SendEventPort
P [4122] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus)
            and ((I[[Flow_Rate_Checker::num_under,now]] > 12000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) <= 0))
                and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) >
                0))) >>
S [4369] ->
Q [3949] << I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true >>
``` -/
theorem «square_bolus_under.1.1» : holds (cond% << square_bolus_under_1_1 :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus)
      and ((I[[Flow_Rate_Checker::num_under,now]] > 12000 + 1) or
      (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (realOf(I[[downstream_flow_rate::itm::value,now]]) -
      (1 / 36000000000) <= 0)) and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) > 0))))
    implies
    (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have gt : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLt (ofInt n) x → n < valNat x := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLt_ofInt.mp h1
    omega
  have le : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLe x (ofInt n) → valNat x ≤ n := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLe_ofInt.mp h1
    omega
  have hN : valNat _ = 12000 := (congrArg valNat hNc).trans (valNat_ofInt 12000)
  have hNS : valNat (Get Q ns now) = 200 := (congrArg valNat hNs).trans (valNat_ofInt 200)
  have hF : valNat (Get Q ff now) = 2 := (congrArg valNat hFf).trans (valNat_ofInt 2)
  have hF2 : ((valNat (Get Q ff now) : ℕ) : ℝ) = 2 := by rw [hF]; norm_num
  have hM0 := congrArg realOf hMf
  have hMP := congrArg realOf hMp
  have hbig : ((12000 : Set Item) + 1) = ofInt (12001 : ℕ) := (ofInt_add 12000 1).trans (congrArg ofInt (by norm_num))
  obtain ⟨⟨⟨hs, -, hU⟩, -, -, hm⟩, hG⟩ := hP
  refine hCU.mpr ⟨hm, ?_⟩
  rcases hG with h | ⟨⟨h1, h2⟩, h3⟩
  · -- under tolerance in each of more than 12001 samples
    have h4 := gt hi3 (hbig ▸ h)
    exact Or.inl ⟨fun s hs => hU.1.1 s (lt_of_lt_of_le hs (by rw [hN]; omega)),
      fun s hs => hU.1.2 s (lt_of_lt_of_le hs (by rw [hN]; omega))⟩
  · -- stopped
    have h4 := gt (n := 200) hi1 h1
    refine Or.inr ⟨fun s h => hs.1 s (lt_of_lt_of_le h (by rw [hNS]; omega)), ?_, ?_⟩
    · exact le_of_eq_of_le (hM0.symm.trans hMP)
        (le_of_le_of_eq (sub_nonpos.mp (le_of_le_of_eq h2 Nat.cast_zero)) hMt.symm)
    · exact lt_of_eq_of_lt (congrArg (· * (2 : ℝ)) hMt)
        (sub_pos.mp (lt_of_eq_of_lt Nat.cast_zero.symm h3))

/-- Flow_Rate_Checker.i: <<P and square_bolus_underinfusion@now and Occurs(square_bolus_underinfusion,now)>> -> <<Q>> for output on event port square_bolus_underinfusion (SendEventPort) in square_bolus_under.1

`P implies Q` at every instant `now`.

```
From: Flow_Rate_Checker.i::square_bolus_under.1
By: SendEventPort
P [4122] << ((COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus)
                and ((I[[Flow_Rate_Checker::num_under,now]] > 12000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) <= 0))
                and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) >
                0))))
            and square_bolus_underinfusion@now
            and Occurs(square_bolus_underinfusion,now) >>
S [4369] ->
Q [4103] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
``` -/
theorem «square_bolus_under.1.2» : holds (cond% << square_bolus_under_1_2 : square_bolus_underinfusion~Occurrence :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    (((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus)
      and ((I[[Flow_Rate_Checker::num_under,now]] > 12000 + 1) or
      (((I[[Flow_Rate_Checker::num_settled,now]] > 200) and (realOf(I[[downstream_flow_rate::itm::value,now]]) -
      (1 / 36000000000) <= 0)) and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) > 0))))
      and square_bolus_underinfusion@now and Occurs(square_bolus_underinfusion,now))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1.1.1, hP.1.1.2.1⟩

/-- Flow_Rate_Checker.i: <<M(judge_square_bolus) and x>> -> <<M(no_fault)>> for square_bolus_well: judge_square_bolus-[x]->no_fault{}

`P implies Q` at every instant `now`.

```
P [4122] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus)
            and (((I[[Flow_Rate_Checker::num_over,now]] <= 12000 + 1)
                and (I[[Flow_Rate_Checker::num_under,now]] <= 12000 + 1))
                and ((I[[Flow_Rate_Checker::num_settled,now]] <= 200)
                or (((I[[Flow_Rate_Checker::num_over,now]] = 0)
                or (realOf(I[[downstream_flow_rate::itm::value,now]]) <=
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))
                and ((realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) > 0)
                or (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) <=
                0))))) >>
S [4374] ->
Q [4126] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and NO_FAULT() >>
``` -/
theorem square_bolus_well : holds (cond% << square_bolus_well :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    ((((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus)
      and (((I[[Flow_Rate_Checker::num_over,now]] <= 12000 + 1)
      and (I[[Flow_Rate_Checker::num_under,now]] <= 12000 + 1))
      and ((I[[Flow_Rate_Checker::num_settled,now]] <= 200) or (((I[[Flow_Rate_Checker::num_over,now]] = 0)
      or (realOf(I[[downstream_flow_rate::itm::value,now]]) <= realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))
      and ((realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) > 0)
      or (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) <= 0))))))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (not (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  have nat : ∀ {x : Set Item}, SFS.IntLe 0 x → ∃ k : ℕ, x = ofInt k := by
    rintro x ⟨m, k, hm, hk, h⟩
    unfold IsInt at hm hk
    have hm0 : (0 : ℤ) = m := ofInt_injective hm
    exact ⟨k.toNat, by rw [hk, Int.toNat_of_nonneg (hm0 ▸ h)]⟩
  have gt : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLt (ofInt n) x → n < valNat x := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLt_ofInt.mp h1
    omega
  have le : ∀ {x : Set Item} {n : ℕ}, SFS.IntLe 0 x → SFS.IntLe x (ofInt n) → valNat x ≤ n := by
    intro x n h h1
    obtain ⟨k, rfl⟩ := nat h
    rw [valNat_ofInt]
    have := intLe_ofInt.mp h1
    omega
  have hN : valNat _ = 12000 := (congrArg valNat hNc).trans (valNat_ofInt 12000)
  have hNS : valNat (Get Q ns now) = 200 := (congrArg valNat hNs).trans (valNat_ofInt 200)
  have hF : valNat (Get Q ff now) = 2 := (congrArg valNat hFf).trans (valNat_ofInt 2)
  have hF2 : ((valNat (Get Q ff now) : ℕ) : ℝ) = 2 := by rw [hF]; norm_num
  have hM0 := congrArg realOf hMf
  have hMP := congrArg realOf hMp
  have hbig : ((12000 : Set Item) + 1) = ofInt (12001 : ℕ) := (ofInt_add 12000 1).trans (congrArg ofInt (by norm_num))
  obtain ⟨⟨⟨hs, hO, hU⟩, hp, -, hm⟩, ⟨h1, h2⟩, h3⟩ := hP
  have h1' := le hi2 (hbig ▸ h1)
  have h2' := le hi3 (hbig ▸ h2)
  -- the mode is not Off, so num_settled counts all the samples of this mode and setting
  have hs' := hs.2.resolve_left fun h => PO.enumItem_ne (by decide) (hm.symm.trans h)
  have hst : (∀ s, s < valNat (Get Q ns now) + 1 → _) → ¬ SFS.IntLe _ (200 : Set Item) :=
    fun h h4 => hs' fun s h5 => h s (lt_of_lt_of_le h5 (by
      have := le (n := 200) hi1 h4
      rw [hNS]; omega))
  have nO := fun h : _ = trueItem => (hCO.mp h).2.elim
    (fun h => hO.2 ⟨fun s hs => h.1 s (lt_of_lt_of_le hs (by rw [hN]; omega)),
      fun s hs => h.2 s (lt_of_lt_of_le hs (by rw [hN]; omega))⟩)
    (fun h => (h3.resolve_left (hst h.1)).1.elim
      (fun h4 => hO.2 (by
        have h5 := (congrArg valNat h4).trans (valNat_ofInt 0)
        refine ⟨fun s hs => ?_, fun s hs => ?_⟩ <;>
          obtain rfl : s = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq hs (congrArg (· + 1) h5))
        · exact h.1 0 (Nat.succ_pos _)
        · exact h.2.1))
      (fun h4 => (lt_irrefl _ (lt_of_lt_of_le (lt_of_eq_of_lt
          (congrArg (realOf (Get F ls now) * ·) hF2).symm
          (lt_of_lt_of_eq h.2.2 (hM0.symm.trans hMP))) h4)).elim))
  have nU := fun h : _ = trueItem => (hCU.mp h).2.elim
    (fun h => hU.2 ⟨fun s hs => h.1 s (lt_of_lt_of_le hs (by rw [hN]; omega)),
      fun s hs => h.2 s (lt_of_lt_of_le hs (by rw [hN]; omega))⟩)
    (fun h => (h3.resolve_left (hst h.1)).2.elim
      (fun h4 => (lt_irrefl _ (lt_of_lt_of_le
        (sub_pos.mp (lt_of_eq_of_lt Nat.cast_zero.symm h4))
        (le_of_eq_of_le (hMP.symm.trans hM0) (le_of_le_of_eq h.2.1 hMt)))).elim)
      (fun h4 => (lt_irrefl _ (lt_of_lt_of_le
        (lt_of_eq_of_lt (congrArg (· * (2 : ℝ)) hMt).symm h.2.2)
        (sub_nonpos.mp (le_of_le_of_eq h4 Nat.cast_zero)))).elim))
  exact ⟨⟨hs, hO, hU⟩, hp, fun h => PO.enumItem_ne (by decide) (hm.symm.trans (hBO.mp h).1), fun h => PO.enumItem_ne (by decide) (hm.symm.trans (hBU.mp h).1), fun h => PO.enumItem_ne (by decide) (hm.symm.trans (hPO.mp h).1),
    fun h => PO.enumItem_ne (by decide) (hm.symm.trans (hPU.mp h).1), nO, nU⟩

/-- Flow_Rate_Checker.i: <<M(no_fault) and x>> -> <<M(checking)>> for checked: no_fault-[x]->checking{}

`P implies Q` at every instant `now`.

```
P [4126] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and NO_FAULT() >>
S [4386] ->
Q [4103] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
``` -/
theorem checked : holds (cond% << checked :  :
    (((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Basal_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true) iff
      (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      valNat(I[[iPCA_Properties::Free_Flow_Factor,now]]))))) and
      ((I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <=
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) >
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) * 2))))
      and (I[[Flow_Rate_Checker::MEASURED,now]] = I[[downstream_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::SETTING,now]] = I[[infusion_flow_rate::itm::value,now]])
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[pumping_mode::itm::value,now]])
      and (0 <= I[[Flow_Rate_Checker::num_settled,now]]) and (0 <= I[[Flow_Rate_Checker::num_over,now]])
      and (0 <= I[[Flow_Rate_Checker::num_under,now]]) and (I[[Flow_Rate_Checker::MEASURED,now]] =
      (I[[Flow_Rate_Checker::MEASURED,now]])^0) and (I[[Flow_Rate_Checker::SETTING,now]] =
      (I[[Flow_Rate_Checker::SETTING,now]])^0) and (I[[Flow_Rate_Checker::MODE,now]] =
      (I[[Flow_Rate_Checker::MODE,now]])^0) and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
      ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then 0
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::PatientButton) then (if realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) +
      realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <= realOf(I[[iPCA_Properties::Max_Rate,now]])
      then realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartSquareBolus or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus)
      then (if realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]]) <=
      realOf(I[[iPCA_Properties::Max_Rate,now]]) then realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]) /
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]]) + realOf(I[[iPCA_Assertions::BASAL_RATE,now]])
      else realOf(I[[iPCA_Properties::Max_Rate,now]])) else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[iPCA_Assertions::BASAL_RATE,now]])))^0) and
      (realOf(I[[downstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MEASURED_FLOW_RATE,now]]))^0)
      and (I[[pumping_mode::itm::value,now]] = ((if (I[[iPCA_Assertions::LAST_ACTION_A,now]] =
      LastAction::SafetyStopPump or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = (1 / 36000000000))
      and (I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]] = 2000)
      and (I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]] = 12000))
    implies
    (((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (not (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)))
    implies
    ((((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_settled,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
      or not (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_settled,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))))) and (((forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) =
      I[[Flow_Rate_Checker::last_mode,now]] and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      valNat(I[[Flow_Rate_Checker::num_over,now]]) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1, hP.2.1⟩

end FRC_2.Flow_Rate_Checker.i
