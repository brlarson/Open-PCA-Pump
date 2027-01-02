import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# FRC_1:  FRC_0.po with successions reduced

Generated from `FRC_1.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace FRC_1.Flow_Rate_Checker.i

/-- Flow_Rate_Checker.i: Serban's Theorem:  disjunction of execute conditions leaving state compare, <<M(compare)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [2362] << COUNTS(1) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
S [2361] ->
Q [2396] << ((I[[pumping_mode::itm::value,now]] = I[[Flow_Rate_Checker::last_mode,now]])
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and (0 <= realOf(I[[Flow_Rate_Checker::SETTING,now]]))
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then 0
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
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
P [2365] << COUNTS(1) and CURRENT() >>
S [2364] ->
Q [2429] << (realOf(I[[downstream_flow_rate::itm::value,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                ((1 / 7200000000) + (realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 0.01)))
            or (realOf(I[[downstream_flow_rate::itm::value,now]]) <
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
                ((1 / 7200000000) + (realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 0.01)))
            or ((realOf(I[[downstream_flow_rate::itm::value,now]]) <=
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                ((1 / 7200000000) + (realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 0.01)))
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) >=
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
                ((1 / 7200000000) + (realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 0.01)))) >>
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and (0 <= realOf(I[[Flow_Rate_Checker::SETTING,now]]))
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then 0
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
    implies
    ((realOf(I[[downstream_flow_rate::itm::value,now]]) > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      ((1 / 7200000000) + (realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 0.01)))
      or (realOf(I[[downstream_flow_rate::itm::value,now]]) < realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      ((1 / 7200000000) + (realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 0.01)))
      or ((realOf(I[[downstream_flow_rate::itm::value,now]]) <= realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      ((1 / 7200000000) + (realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 0.01)))
      and (realOf(I[[downstream_flow_rate::itm::value,now]]) >= realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      ((1 / 7200000000) + (realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 0.01)))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  clear hA hP
  exact (lt_or_ge _ _).imp id fun h => (lt_or_ge _ _).imp id fun h' => ⟨h, h'⟩

/-- Flow_Rate_Checker.i: Serban's Theorem:  disjunction of execute conditions leaving state judge, <<M(judge)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [2367] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() >>
S [2366] ->
Q [2526] << (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and (0 <= realOf(I[[Flow_Rate_Checker::SETTING,now]]))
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then 0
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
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
P [2370] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal >>
S [2369] ->
Q [2548] << ((I[[Flow_Rate_Checker::num_over,now]] > 60000 + 1)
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and (0 <= realOf(I[[Flow_Rate_Checker::SETTING,now]]))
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then 0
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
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
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct me ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hFw, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol₀, hMe, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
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
P [2374] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus >>
S [2373] ->
Q [2586] << ((I[[Flow_Rate_Checker::num_over,now]] > 2000 + 1)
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and (0 <= realOf(I[[Flow_Rate_Checker::SETTING,now]]))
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then 0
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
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
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct me ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hFw, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol₀, hMe, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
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
P [2378] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus >>
S [2377] ->
Q [2624] << ((I[[Flow_Rate_Checker::num_over,now]] > 12000 + 1)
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and (0 <= realOf(I[[Flow_Rate_Checker::SETTING,now]]))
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then 0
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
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
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct me ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hFw, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol₀, hMe, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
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
P [2349] << I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Off
                and realOf(I[[Flow_Rate_Checker::last_setting,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 1
                and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0
                and (I[[Flow_Rate_Checker::MODE,now]])^0 = PumpingMode::Off
                and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^0 = 0
                and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 = 0 >>
S [2387] ->
Q [2359] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and (0 <= realOf(I[[Flow_Rate_Checker::SETTING,now]]))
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then 0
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0)) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct me ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hFw, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol₀, hMe, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  obtain ⟨hl, hls, h1, h2, h3, hD, hS, hM⟩ := hP
  have hct₀ : (0 : ℝ) < realOf (Get Q ct now) := lt_of_lt_of_eq (by norm_num) hTol₀.symm
  have hme : (0 : ℝ) < realOf (Get Q me now) := lt_of_lt_of_eq (by norm_num) hMe.symm
  have hct : (0 : ℝ) < realOf (Get Q ct now) + realOf (Get F ls now) * realOf (Get Q me now) := by
    have h0 : realOf (Get F ls now) = 0 := hls.trans (by norm_num)
    rw [h0, zero_mul, add_zero]; exact hct₀
  -- the one sample before operation:  off, and no flow, so none is out of tolerance
  refine ⟨⟨⟨fun s h => ?_, Or.inl hl⟩, ⟨⟨fun s h => ?_, fun s h => ?_⟩, fun h => ?_⟩,
    ⟨⟨fun s h => ?_, fun s h => ?_⟩, fun h => ?_⟩⟩, lt_of_lt_of_eq Nat.one_pos h1.symm⟩
  · obtain rfl : s = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq h h1)
    exact ⟨hD.trans hl.symm, (hS.trans hls.symm : _)⟩
  · exact absurd (lt_of_lt_of_eq h h2) (Nat.not_lt_zero s)
  · exact absurd (lt_of_lt_of_eq h h2) (Nat.not_lt_zero s)
  · have h4 : realOf (Get F ls now) + (realOf (Get Q ct now) + realOf (Get F ls now) * realOf (Get Q me now)) < realOf (Get F M (ago P now 0)) :=
      h.2 0 (Nat.succ_pos _)
    have hls' : realOf (Get F ls now) = 0 := hls.trans (by norm_num)
    have hM' : realOf (Get F M (ago P now 0)) = 0 := hM.trans (by norm_num)
    linarith
  · exact absurd (lt_of_lt_of_eq h h3) (Nat.not_lt_zero s)
  · exact absurd (lt_of_lt_of_eq h h3) (Nat.not_lt_zero s)
  · have h4 : realOf (Get F M (ago P now 0)) < realOf (Get F ls now) - (realOf (Get Q ct now) + realOf (Get F ls now) * realOf (Get Q me now)) :=
      h.2 0 (Nat.succ_pos _)
    have hls' : realOf (Get F ls now) = 0 := hls.trans (by norm_num)
    have hM' : realOf (Get F M (ago P now 0)) = 0 := hM.trans (by norm_num)
    linarith

/-- Flow_Rate_Checker.i: <<AGED(M(checking)) and x>> -> <<M(compare)>> for each_period: checking-[x]->compare{}

`P implies Q` at every instant `now`.

```
P [2359] << ((((forall s~Nat are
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
                                                           + (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                           + realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                           * realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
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
                                                                               + (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                                               + realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                                               * realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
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
                                                                                                   - (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                                                                   + realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                                                                   * realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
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
                                                                                                   - (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]])
                                                                                                   + realOf(I[[Flow_Rate_Checker::last_setting,now]])
                                                                                                   * realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
                                                                                                 and
                                                     valNat(I[[Flow_Rate_Checker::num_settled,now]])
                                                                                                   > 0)
            and ElapsedSince(checking,realOf(I[[Flow_Rate_Checker::period_s,now]]),now)
            and (forall u~Instant in birth(checking) ., now are
                   not ElapsedSince(checking,realOf(I[[Flow_Rate_Checker::period_s,u]]),u)) >>
S [2391] ->
Q [2362] << COUNTS(1) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and (0 <= realOf(I[[Flow_Rate_Checker::SETTING,now]]))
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then 0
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < ((valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1))
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-((s + 0) + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-((s + 0) + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1) implies
      (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-((s + 0) + 1)) > realOf(I[[Flow_Rate_Checker::last_setting,now]])
      + (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < ((valNat(I[[Flow_Rate_Checker::num_under,now]])))
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-((s + 0) + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-((s + 0) + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      (valNat(I[[Flow_Rate_Checker::num_under,now]])) implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-((s + 0)
      + 1)) < realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < ((valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1))
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-((s + 0) + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-((s + 0) + 1)) =
      realOf(I[[Flow_Rate_Checker::last_setting,now]]))) and (forall s~Nat are s <
      (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1) implies
      (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-((s + 0) + 1)) < realOf(I[[Flow_Rate_Checker::last_setting,now]])
      - (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the dispatch's precondition is AGED(M(checking)):  each sample a period older
  exact hP.1

/-- Flow_Rate_Checker.i: <<M(compare) and x>> -> <<M(count)>> for same: compare-[x]->count{}

`P implies Q` at every instant `now`.

```
P [2362] << (COUNTS(1) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0)
            and ((I[[pumping_mode::itm::value,now]] = I[[Flow_Rate_Checker::last_mode,now]])
                and (realOf(I[[infusion_flow_rate::itm::value,now]]) =
                realOf(I[[Flow_Rate_Checker::last_setting,now]]))) >>
S [2396] ->
Q [2365] << COUNTS(1) and CURRENT() >>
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and (0 <= realOf(I[[Flow_Rate_Checker::SETTING,now]]))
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then 0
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 1)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 1)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 1)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
      and (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct me ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hFw, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol₀, hMe, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  exact ⟨hP.1.1, hDp.trans hP.2.1, (congrArg realOf hSp).trans hP.2.2⟩

/-! ### Flow_Rate_Checker.i::changed.1

Flow_Rate_Checker.i: <<P>> S1 <<Q1>> in sequential composition for changed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::changed
By: reduce succession
P [2362] << (COUNTS(1) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0)
            and ((not (I[[pumping_mode::itm::value,now]] = I[[Flow_Rate_Checker::last_mode,now]]))
                or (not (realOf(I[[infusion_flow_rate::itm::value,now]]) =
                realOf(I[[Flow_Rate_Checker::last_setting,now]])))) >>
S [2406] assign num_settled := 0
Q [2407] << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::changed.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Flow_Rate_Checker.i::changed.2

Flow_Rate_Checker.i: <<Q1>> S2 <<Q2>> in sequential composition for changed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::changed
By: reduce succession
P [2407] << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0 >>
S [2409] assign num_over := 0
Q [2410] << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0 >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::changed.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Flow_Rate_Checker.i::changed.3

Flow_Rate_Checker.i: <<Q2>> S3 <<Q3>> in sequential composition for changed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::changed
By: reduce succession
P [2410] << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0 >>
S [2413] assign num_under := 0
Q [2414] << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0 >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::changed.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Flow_Rate_Checker.i::changed.4

Flow_Rate_Checker.i: <<Q3>> S4 <<Q4>> in sequential composition for changed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::changed
By: reduce succession
P [2414] << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0 >>
S [2418] assign last_mode := pumping_mode.itm.value
Q [2419] << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0
                and I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]] >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::changed.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Flow_Rate_Checker.i::changed.5

Flow_Rate_Checker.i: <<Q4>> S5 <<Q>> in sequential composition for changed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::changed
By: reduce succession
P [2419] << CHANGED() and valNat(I[[Flow_Rate_Checker::num_settled,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_over,now]]) = 0
                and valNat(I[[Flow_Rate_Checker::num_under,now]]) = 0
                and I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]] >>
S [2424] assign last_setting := infusion_flow_rate.itm.value
Q [2365] << COUNTS(1) and CURRENT() >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::changed.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Flow_Rate_Checker.i::too_much.1

Flow_Rate_Checker.i: <<P>> S1 <<Q1>> in sequential composition for too_much

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::too_much
By: reduce succession
P [2365] << (COUNTS(1) and CURRENT())
            and (realOf(I[[downstream_flow_rate::itm::value,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                ((1 / 7200000000) + (realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 0.01))) >>
S [2436] assign num_settled := num_settled + 1
Q [2437] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and OVERS(1) and UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])) >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::too_much.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Flow_Rate_Checker.i::too_much.2

Flow_Rate_Checker.i: <<Q1>> S2 <<Q2>> in sequential composition for too_much

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::too_much
By: reduce succession
P [2437] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and OVERS(1) and UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])) >>
S [2444] assign num_over := num_over + 1
Q [2445] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and OVERS(0) and UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])) >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::too_much.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Flow_Rate_Checker.i::too_much.3

Flow_Rate_Checker.i: <<Q2>> S3 <<Q>> in sequential composition for too_much

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::too_much
By: reduce succession
P [2445] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and OVERS(0) and UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])) >>
S [2452] assign num_under := 0
Q [2367] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::too_much.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Flow_Rate_Checker.i::too_little.1

Flow_Rate_Checker.i: <<P>> S1 <<Q1>> in sequential composition for too_little

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::too_little
By: reduce succession
P [2365] << (COUNTS(1) and CURRENT())
            and (realOf(I[[downstream_flow_rate::itm::value,now]]) <
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
                ((1 / 7200000000) + (realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 0.01))) >>
S [2464] assign num_settled := num_settled + 1
Q [2465] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and OVERS(1) and UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) <
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
                (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])) >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::too_little.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Flow_Rate_Checker.i::too_little.2

Flow_Rate_Checker.i: <<Q1>> S2 <<Q2>> in sequential composition for too_little

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::too_little
By: reduce succession
P [2465] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and OVERS(1) and UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) <
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
                (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])) >>
S [2472] assign num_over := 0
Q [2473] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and OVERS(0) and UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) <
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
                (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])) >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::too_little.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Flow_Rate_Checker.i::too_little.3

Flow_Rate_Checker.i: <<Q2>> S3 <<Q>> in sequential composition for too_little

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::too_little
By: reduce succession
P [2473] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and OVERS(0) and UNDERS(1) and realOf(I[[Flow_Rate_Checker::MEASURED,now]]) <
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
                (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])) >>
S [2480] assign num_under := num_under + 1
Q [2367] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::too_little.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Flow_Rate_Checker.i::in_tolerance.1

Flow_Rate_Checker.i: <<P>> S1 <<Q1>> in sequential composition for in_tolerance

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::in_tolerance
By: reduce succession
P [2365] << (COUNTS(1) and CURRENT())
            and ((realOf(I[[downstream_flow_rate::itm::value,now]]) <=
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                ((1 / 7200000000) + (realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 0.01)))
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) >=
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
                ((1 / 7200000000) + (realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 0.01)))) >>
S [2495] assign num_settled := num_settled + 1
Q [2496] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and OVERS(1) and UNDERS(1) and not
                (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))
                and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) <
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
                (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))) >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::in_tolerance.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Flow_Rate_Checker.i::in_tolerance.2

Flow_Rate_Checker.i: <<Q1>> S2 <<Q2>> in sequential composition for in_tolerance

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::in_tolerance
By: reduce succession
P [2496] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and OVERS(1) and UNDERS(1) and not
                (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))
                and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) <
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
                (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))) >>
S [2508] assign num_over := 0
Q [2509] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and OVERS(0) and UNDERS(1) and not
                (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))
                and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) <
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
                (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))) >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::in_tolerance.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Flow_Rate_Checker.i::in_tolerance.3

Flow_Rate_Checker.i: <<Q2>> S3 <<Q>> in sequential composition for in_tolerance

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::in_tolerance
By: reduce succession
P [2509] << SETTLED(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and OVERS(0) and UNDERS(1) and not
                (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
                (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))
                and not (realOf(I[[Flow_Rate_Checker::MEASURED,now]]) <
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
                (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
                realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))) >>
S [2521] assign num_under := 0
Q [2367] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT() >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::in_tolerance.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Flow_Rate_Checker.i: <<M(judge) and x>> -> <<M(judge_basal)>> for is_basal: judge-[x]->judge_basal{}

`P implies Q` at every instant `now`.

```
P [2367] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT())
            and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal) >>
S [2526] ->
Q [2370] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and (0 <= realOf(I[[Flow_Rate_Checker::SETTING,now]]))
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then 0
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1.1, hP.1.2.1, hP.1.2.2, hP.2⟩

/-- Flow_Rate_Checker.i: <<M(judge) and x>> -> <<M(judge_bolus)>> for is_bolus: judge-[x]->judge_bolus{}

`P implies Q` at every instant `now`.

```
P [2367] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT())
            and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus) >>
S [2531] ->
Q [2374] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and (0 <= realOf(I[[Flow_Rate_Checker::SETTING,now]]))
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then 0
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1.1, hP.1.2.1, hP.1.2.2, hP.2⟩

/-- Flow_Rate_Checker.i: <<M(judge) and x>> -> <<M(judge_square_bolus)>> for is_square_bolus: judge-[x]->judge_square_bolus{}

`P implies Q` at every instant `now`.

```
P [2367] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT())
            and (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus) >>
S [2536] ->
Q [2378] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and (0 <= realOf(I[[Flow_Rate_Checker::SETTING,now]]))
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then 0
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (I[[Flow_Rate_Checker::MODE,now]] = I[[Flow_Rate_Checker::last_mode,now]]
      and realOf(I[[Flow_Rate_Checker::SETTING,now]]) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))
      and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1.1, hP.1.2.1, hP.1.2.2, hP.2⟩

/-- Flow_Rate_Checker.i: <<M(judge) and x>> -> <<M(no_fault)>> for unchecked: judge-[x]->no_fault{}

`P implies Q` at every instant `now`.

```
P [2367] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT())
            and (((not (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal))
                and (not (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)))
                and (not (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus))) >>
S [2541] ->
Q [2382] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and NO_FAULT() >>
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and (0 <= realOf(I[[Flow_Rate_Checker::SETTING,now]]))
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then 0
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (not (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct me ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hFw, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol₀, hMe, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
  obtain ⟨⟨hC, hp, -⟩, ⟨h1, h2⟩, h3⟩ := hP
  exact ⟨hC, hp, fun h => h1 (hBO.mp h).1, fun h => h1 (hBU.mp h).1, fun h => h2 (hPO.mp h).1,
    fun h => h2 (hPU.mp h).1, fun h => h3 (hCO.mp h).1, fun h => h3 (hCU.mp h).1⟩

/-! ### Flow_Rate_Checker.i::basal_over.1

Flow_Rate_Checker.i: <<P>> S1 <<Q>> in sequential composition for basal_over

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::basal_over
By: reduce succession
P [2370] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)
            and ((I[[Flow_Rate_Checker::num_over,now]] > 60000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (I[[Flow_Rate_Checker::num_over,now]] > 0))
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))) >>
S [2555] send new AadlEvent() via basal_overinfusion
Q [2359] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::basal_over.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Flow_Rate_Checker.i::basal_under.1

Flow_Rate_Checker.i: <<P>> S1 <<Q>> in sequential composition for basal_under

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::basal_under
By: reduce succession
P [2370] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Basal)
            and ((I[[Flow_Rate_Checker::num_under,now]] > 60000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) <= 0))
                and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) >
                0))) >>
S [2569] send new AadlEvent() via basal_underinfusion
Q [2359] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::basal_under.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Flow_Rate_Checker.i: <<M(judge_basal) and x>> -> <<M(no_fault)>> for basal_well: judge_basal-[x]->no_fault{}

`P implies Q` at every instant `now`.

```
P [2370] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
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
S [2574] ->
Q [2382] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and NO_FAULT() >>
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and (0 <= realOf(I[[Flow_Rate_Checker::SETTING,now]]))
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then 0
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (not (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct me ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hFw, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol₀, hMe, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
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

/-! ### Flow_Rate_Checker.i::bolus_over.1

Flow_Rate_Checker.i: <<P>> S1 <<Q>> in sequential composition for bolus_over

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::bolus_over
By: reduce succession
P [2374] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)
            and ((I[[Flow_Rate_Checker::num_over,now]] > 2000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (I[[Flow_Rate_Checker::num_over,now]] > 0))
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))) >>
S [2593] send new AadlEvent() via bolus_overinfusion
Q [2359] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::bolus_over.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Flow_Rate_Checker.i::bolus_under.1

Flow_Rate_Checker.i: <<P>> S1 <<Q>> in sequential composition for bolus_under

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::bolus_under
By: reduce succession
P [2374] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus)
            and ((I[[Flow_Rate_Checker::num_under,now]] > 2000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) <= 0))
                and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) >
                0))) >>
S [2607] send new AadlEvent() via bolus_underinfusion
Q [2359] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::bolus_under.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Flow_Rate_Checker.i: <<M(judge_bolus) and x>> -> <<M(no_fault)>> for bolus_well: judge_bolus-[x]->no_fault{}

`P implies Q` at every instant `now`.

```
P [2374] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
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
S [2612] ->
Q [2382] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and NO_FAULT() >>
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and (0 <= realOf(I[[Flow_Rate_Checker::SETTING,now]]))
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then 0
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (not (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct me ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hFw, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol₀, hMe, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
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

/-! ### Flow_Rate_Checker.i::square_bolus_over.1

Flow_Rate_Checker.i: <<P>> S1 <<Q>> in sequential composition for square_bolus_over

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::square_bolus_over
By: reduce succession
P [2378] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus)
            and ((I[[Flow_Rate_Checker::num_over,now]] > 12000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (I[[Flow_Rate_Checker::num_over,now]] > 0))
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) >
                realOf(I[[Flow_Rate_Checker::last_setting,now]]) * 2))) >>
S [2631] send new AadlEvent() via square_bolus_overinfusion
Q [2359] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::square_bolus_over.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Flow_Rate_Checker.i::square_bolus_under.1

Flow_Rate_Checker.i: <<P>> S1 <<Q>> in sequential composition for square_bolus_under

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Flow_Rate_Checker.i::square_bolus_under
By: reduce succession
P [2378] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
                and I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus)
            and ((I[[Flow_Rate_Checker::num_under,now]] > 12000 + 1)
                or (((I[[Flow_Rate_Checker::num_settled,now]] > 200)
                and (realOf(I[[downstream_flow_rate::itm::value,now]]) - (1 / 36000000000) <= 0))
                and (realOf(I[[Flow_Rate_Checker::last_setting,now]]) - ((1 / 36000000000) * 2) >
                0))) >>
S [2645] send new AadlEvent() via square_bolus_underinfusion
Q [2359] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
```

Reduced in `FRC_2` (its obligations derived from `Flow_Rate_Checker.i::square_bolus_under.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FRC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Flow_Rate_Checker.i: <<M(judge_square_bolus) and x>> -> <<M(no_fault)>> for square_bolus_well: judge_square_bolus-[x]->no_fault{}

`P implies Q` at every instant `now`.

```
P [2378] << (COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and CURRENT()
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
S [2650] ->
Q [2382] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and NO_FAULT() >>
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and (0 <= realOf(I[[Flow_Rate_Checker::SETTING,now]]))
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then 0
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and
      (not (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      and not (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true)))) >>) := by
  simp only [holds, id]; intro bo A lm F nb Q P D S ls M ct me ns ff; intros; rename_i now hA hP
  obtain ⟨hBO, hBU, hPO, hPU, hCO, hCU, hFw, hMp, hSp, hDp, hi1, hi2, hi3, hMf, hSf, hDf, -, -, -, hTol₀, hMe, hNb, hNs, hFf, hMt, hNp, hNc⟩ := hA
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
P [2382] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 and NO_FAULT() >>
S [2662] ->
Q [2359] << COUNTS(0) and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0 >>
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Patient_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Patient_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and ((I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true)
      iff (I[[Flow_Rate_Checker::last_mode,now]] = PumpingMode::Clinician_Bolus
      and (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[iPCA_Properties::Clinician_Bolus_Flow_Periods,now]]) + 2)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 > realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      or (((forall s~Nat are s < (valNat(I[[iPCA_Properties::Flow_Settling_Periods,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]]))))
      and (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^0 <= realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      and realOf(I[[Flow_Rate_Checker::last_setting,now]]) > realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]])
      * 2)))) and (0 <= realOf(I[[Flow_Rate_Checker::SETTING,now]]))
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then 0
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
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PowerOn) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal))^0) and (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) =
      (1 / 7200000000)) and (realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]) = 0.01)
      and (I[[iPCA_Properties::Basal_Flow_Periods,now]] = 60000)
      and (I[[iPCA_Properties::Flow_Settling_Periods,now]] = 200) and (I[[iPCA_Properties::Free_Flow_Factor,now]] = 2)
      and (realOf(I[[iPCA_Properties::Least_Measured_Flow_Rate,now]]) = (1 / 36000000000))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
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
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_over,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) >
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) +
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]])))))
      and (((forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < valNat(I[[Flow_Rate_Checker::num_under,now]])
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))
      and not ((forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies ((I[[Flow_Rate_Checker::MODE,now]])^(-(s + 0)) = I[[Flow_Rate_Checker::last_mode,now]]
      and (realOf(I[[Flow_Rate_Checker::SETTING,now]]))^(-(s + 0)) = realOf(I[[Flow_Rate_Checker::last_setting,now]])))
      and (forall s~Nat are s < (valNat(I[[Flow_Rate_Checker::num_under,now]]) + 1)
      implies (realOf(I[[Flow_Rate_Checker::MEASURED,now]]))^(-(s + 0)) <
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) -
      (realOf(I[[iPCA_Properties::Commanded_Drug_Flow_Rate_Tolerance,now]]) +
      realOf(I[[Flow_Rate_Checker::last_setting,now]]) *
      realOf(I[[iPCA_Properties::Measured_Drug_Flow_Rate_Tolerance,now]]))))))
      and valNat(I[[Flow_Rate_Checker::num_settled,now]]) > 0)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1, hP.2.1⟩

end FRC_1.Flow_Rate_Checker.i
