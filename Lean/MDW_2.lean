import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# MDW_2:  MDW_1.po with atomic actions reduced

Generated from `MDW_2.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace MDW_2.Max_Drug_Per_Hour_Watcher.i

/-- Max_Drug_Per_Hour_Watcher.i: <<M(watching)>> -> <<I>> from invariant I when complete state watching has Assertion <<M(watching)>> in its definition.

`P implies Q` at every instant `now`.

```
P [141] << LAST_HOUR() >>
S [140] ->
Q [106] << WINDOW(0) >>
``` -/
theorem watching_invariant : holds (cond% << watching_invariant :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    (((((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <=
      valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))))
    implies
    (((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <=
      valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP

/-- Max_Drug_Per_Hour_Watcher.i: Serban's Theorem:  disjunction of execute conditions leaving state check_max, <<M(check_max)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [143] << WINDOW(1) >>
S [142] ->
Q [160] << (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >=
               realOf(I[[max_drug_per_hour::itm::value,now]]))
           or (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) <
               realOf(I[[max_drug_per_hour::itm::value,now]])) >>
``` -/
theorem check_max_serban : holds (cond% << check_max_serban :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    ((((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <=
      valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])))
    implies
    ((realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >= realOf(I[[max_drug_per_hour::itm::value,now]]))
      or (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) < realOf(I[[max_drug_per_hour::itm::value,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact le_or_gt _ _

/-- Max_Drug_Per_Hour_Watcher.i: Serban's Theorem:  disjunction of execute conditions leaving state check_near, <<M(check_near)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [145] << WINDOW(1) >>
S [144] ->
Q [178] << (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >=
               realOf(I[[max_drug_per_hour::itm::value,now]]) * 0.95)
           or (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) <
               realOf(I[[max_drug_per_hour::itm::value,now]]) * 0.95) >>
``` -/
theorem check_near_serban : holds (cond% << check_near_serban :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    ((((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <=
      valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])))
    implies
    ((realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >= realOf(I[[max_drug_per_hour::itm::value,now]]) * 0.95)
      or (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) < realOf(I[[max_drug_per_hour::itm::value,now]]) * 0.95))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact le_or_gt _ _

/-- Max_Drug_Per_Hour_Watcher.i: Serban's Theorem:  disjunction of execute conditions leaving state sample, <<M(sample)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [147] << WINDOW(1) >>
S [146] ->
Q [198] << (I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] < 3600)
           or (I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] = 3600) >>
``` -/
theorem sample_serban : holds (cond% << sample_serban :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    ((((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <=
      valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])))
    implies
    ((I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] < 3600) or
      (I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] = 3600))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨hRate, -, -, -, ⟨m, k, hm, hk, h0k⟩, -, -, -, hSPH⟩ := hA
  obtain ⟨-, -, -, hle⟩ := hP
  -- at most 3600 samples, a natural number k:  fewer, or 3600
  have hN : _ = (3600 : ℕ) := (congrArg valNat hSPH).trans (valNat_ofInt 3600)
  unfold IsInt at hm hk
  have hk' := (congrArg valNat hk).trans (valNat_ofInt k)
  have hm0 : (0 : ℤ) = m := ofInt_injective hm
  have hle' : k.toNat ≤ 3600 := by rw [← hk', ← hN]; exact hle
  rw [hk]
  rcases lt_or_eq_of_le hle' with h | h
  · exact Or.inl (intLt_ofInt.mpr (show k < 3600 by omega))
  · have h3 : k = 3600 := by omega
    exact Or.inr (congrArg ofInt h3)

/-- Max_Drug_Per_Hour_Watcher.i: <<M(powerOn) and x>> -> <<M(watching)>> for begin: powerOn-[x]->watching{}

`P implies Q` at every instant `now`.

```
P [135] << I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] = 0
               and realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = 0 and (forall s~Nat are
                     (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-s) = 0) >>
S [151] ->
Q [141] << LAST_HOUR() >>
``` -/
theorem begin : holds (cond% << begin :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    ((I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] = 0 and realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = 0
      and (forall s~Nat are (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-s) = 0))
    implies
    ((((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <=
      valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨h0, hT, hE⟩ := hP
  have hn := (congrArg valNat h0).trans (valNat_ofInt 0)
  -- no samples, and nothing infused before:  the hour's total is 0
  refine ⟨fun s hs => absurd (lt_of_lt_of_eq hs hn) (Nat.not_lt_zero s), fun _ s _ => hE s, ?_,
    le_of_eq_of_le hn (Nat.zero_le _)⟩
  refine Eq.trans hT (Eq.symm ?_)
  refine (tsum_congr fun s => ?_).trans tsum_zero
  exact Set.indicator_apply_eq_zero.mpr fun _ => hE s

/-- Max_Drug_Per_Hour_Watcher.i: <<AGED(M(watching)) and x>> -> <<M(check_max)>> for each_second: watching-[x]->check_max{}

`P implies Q` at every instant `now`.

```
P [141] << (((forall s~Nat are
                s < (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]))
                    implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
                    (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-((s + 0) + 1)))
                    and ((valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])) <
                    valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) implies (forall s~Nat are
                          (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])) <= s
                              implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-((s + 0) +
                              1)) = 0)) and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) =
                              (sumof s~Nat in 0 ..
                              (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
                              (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-((s + 0) + 1))))
                              and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <=
                              valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])))
           and ElapsedSince(watching,realOf(I[[Max_Drug_Per_Hour_Watcher::period_s,now]]),now)
           and (forall u~Instant in birth(watching) ., now are
                  not ElapsedSince(watching,realOf(I[[Max_Drug_Per_Hour_Watcher::period_s,u]]),u))
                      >>
S [155] ->
Q [143] << WINDOW(1) >>
``` -/
theorem each_second : holds (cond% << each_second : watching~Occurrence :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    (((((forall s~Nat are s < (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]))
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-((s + 0) + 1)))
      and ((valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])) <
      valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) implies
      (forall s~Nat are (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-((s + 0) + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-((s + 0) + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <=
      valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))) and
      ElapsedSince(watching,realOf(I[[Max_Drug_Per_Hour_Watcher::period_s,now]]),now)
      and (forall u~Instant in birth(watching) ., now are not
      ElapsedSince(watching,realOf(I[[Max_Drug_Per_Hour_Watcher::period_s,u]]),u)))
    implies
    (((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <=
      valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the dispatch's precondition is AGED(M(watching)):  each sample a period older
  exact hP.1

/-- Max_Drug_Per_Hour_Watcher.i: <<P>> -> <<Q[at_max_drug_per_hour.itm.value := true]>> for assignment (Assignment, wp) in at_max.1

`P implies Q` at every instant `now`.

```
From: Max_Drug_Per_Hour_Watcher.i::at_max.1
By: Assignment
P [143] << WINDOW(1)
           and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >=
               realOf(I[[max_drug_per_hour::itm::value,now]])) >>
S [165] ->
Q [166] << WINDOW(1) and PATIENT_AT_MAX_DRUG_PER_HOUR() >>
``` -/
theorem «at_max.1.1» : holds (cond% << at_max_1_1 :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    ((((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >= realOf(I[[max_drug_per_hour::itm::value,now]])))
    implies
    (((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))
      and (((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨-, hLim, -, -, -, -, hMax, hNear, hSPH⟩ := hA
  obtain ⟨⟨hH, hE, hT, hle⟩, hG⟩ := hP
  have hN : _ = (3600 : ℕ) := (congrArg valNat hSPH).trans (valNat_ofInt 3600)
  have hsum : ∀ (n : ℕ) (f : ℕ → ℝ),
      (∑' a, {a | a ∈ Set.Icc 0 n}.indicator f a) = ∑ a ∈ Finset.range (n + 1), f a := by
    intro n f
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun a ha => Set.indicator_of_mem ?_ _
      exact ⟨Nat.zero_le _, Nat.le_of_lt_succ (Finset.mem_range.mp ha)⟩
    · exact fun b hb => Set.indicator_of_notMem
        (fun h => hb (Finset.mem_range.mpr (Nat.lt_succ_of_le h.2))) _
  -- 1 .. 3600 periods ago is s + 1, s in 0 .. 3599:  the last hour's drug is total
  have hdrug : ∀ (N : ℕ) (R : ℕ → ℝ), 1 ≤ N →
      (∑' s, {s | s ∈ Set.Icc 0 (N - 1)}.indicator (fun s => R (s + 1)) s) =
        ∑' i, {i | i ∈ Set.Icc 1 N}.indicator R i := by
    intro N R h1
    symm
    rw [hsum, Nat.sub_add_cancel h1, tsum_eq_sum (s := Finset.Icc 1 N)]
    · rw [Finset.sum_congr rfl fun a ha => Set.indicator_of_mem
        (show a ∈ {i | i ∈ Set.Icc 1 N} from Finset.mem_Icc.mp ha) R, Finset.range_eq_Ico,
        Finset.sum_Ico_add' R 0 N 1]
      rfl
    · exact fun b hb => Set.indicator_of_notMem
        (show b ∉ {i | i ∈ Set.Icc 1 N} from fun h => hb (Finset.mem_Icc.mpr h)) _
  have hd := hT.trans (hdrug _ (fun k => (fun t => realOf (Get _ _ t)) (ago _ _ k)) (hN ▸ by norm_num))
  refine ⟨⟨hH, hE, hT, hle⟩, ?_⟩
  -- total is the last hour's drug, and the limit read is the one now
  refine le_of_eq_of_le (Eq.trans hLim (Eq.symm hMax)) (le_of_le_of_eq hG ?_)
  exact hd

/-- Max_Drug_Per_Hour_Watcher.i: <<P>> -> <<M(at_max_drug_per_hour)>> for output on event port at_max_drug_per_hour (SendEventPort) in at_max.2

`P implies Q` at every instant `now`.

```
From: Max_Drug_Per_Hour_Watcher.i::at_max.2
By: SendEventPort
P [166] << WINDOW(1) and PATIENT_AT_MAX_DRUG_PER_HOUR() >>
S [168] ->
Q [32] << PATIENT_AT_MAX_DRUG_PER_HOUR() >>
``` -/
theorem «at_max.2.1» : holds (cond% << at_max_2_1 :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    ((((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))
      and (((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))
    implies
    ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the port's guaranty, what the assignment's outline ends with
  exact hP.2

/-- Max_Drug_Per_Hour_Watcher.i: <<P and at_max_drug_per_hour@now and Occurs(at_max_drug_per_hour,now)>> -> <<Q>> for output on event port at_max_drug_per_hour (SendEventPort) in at_max.2

`P implies Q` at every instant `now`.

```
From: Max_Drug_Per_Hour_Watcher.i::at_max.2
By: SendEventPort
P [166] << (WINDOW(1) and PATIENT_AT_MAX_DRUG_PER_HOUR())
           and at_max_drug_per_hour@now
           and Occurs(at_max_drug_per_hour,now) >>
S [168] ->
Q [145] << WINDOW(1) >>
``` -/
theorem «at_max.2.2» : holds (cond% << at_max_2_2 : at_max_drug_per_hour~Occurrence :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    (((((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))
      and (((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))
      and at_max_drug_per_hour@now and Occurs(at_max_drug_per_hour,now))
    implies
    (((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <=
      valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1.1

/-- Max_Drug_Per_Hour_Watcher.i: <<M(check_max) and x>> -> <<M(check_near)>> for below_max: check_max-[x]->check_near{}

`P implies Q` at every instant `now`.

```
P [143] << WINDOW(1)
           and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) <
               realOf(I[[max_drug_per_hour::itm::value,now]])) >>
S [173] ->
Q [145] << WINDOW(1) >>
``` -/
theorem below_max : holds (cond% << below_max :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    ((((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) < realOf(I[[max_drug_per_hour::itm::value,now]])))
    implies
    (((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <=
      valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1

/-- Max_Drug_Per_Hour_Watcher.i: <<P>> -> <<Q[near_max_drug_per_hour.itm.value := true]>> for assignment (Assignment, wp) in near_max.1

`P implies Q` at every instant `now`.

```
From: Max_Drug_Per_Hour_Watcher.i::near_max.1
By: Assignment
P [145] << WINDOW(1)
           and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >=
               realOf(I[[max_drug_per_hour::itm::value,now]]) * 0.95) >>
S [184] ->
Q [185] << WINDOW(1) and PATIENT_NEAR_MAX_DRUG_PER_HOUR() >>
``` -/
theorem «near_max.1.1» : holds (cond% << near_max_1_1 :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    ((((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >= realOf(I[[max_drug_per_hour::itm::value,now]]) * 0.95))
    implies
    (((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))
      and (((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) *
      realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨-, hLim, -, -, -, -, hMax, hNear, hSPH⟩ := hA
  obtain ⟨⟨hH, hE, hT, hle⟩, hG⟩ := hP
  have hN : _ = (3600 : ℕ) := (congrArg valNat hSPH).trans (valNat_ofInt 3600)
  have hsum : ∀ (n : ℕ) (f : ℕ → ℝ),
      (∑' a, {a | a ∈ Set.Icc 0 n}.indicator f a) = ∑ a ∈ Finset.range (n + 1), f a := by
    intro n f
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun a ha => Set.indicator_of_mem ?_ _
      exact ⟨Nat.zero_le _, Nat.le_of_lt_succ (Finset.mem_range.mp ha)⟩
    · exact fun b hb => Set.indicator_of_notMem
        (fun h => hb (Finset.mem_range.mpr (Nat.lt_succ_of_le h.2))) _
  -- 1 .. 3600 periods ago is s + 1, s in 0 .. 3599:  the last hour's drug is total
  have hdrug : ∀ (N : ℕ) (R : ℕ → ℝ), 1 ≤ N →
      (∑' s, {s | s ∈ Set.Icc 0 (N - 1)}.indicator (fun s => R (s + 1)) s) =
        ∑' i, {i | i ∈ Set.Icc 1 N}.indicator R i := by
    intro N R h1
    symm
    rw [hsum, Nat.sub_add_cancel h1, tsum_eq_sum (s := Finset.Icc 1 N)]
    · rw [Finset.sum_congr rfl fun a ha => Set.indicator_of_mem
        (show a ∈ {i | i ∈ Set.Icc 1 N} from Finset.mem_Icc.mp ha) R, Finset.range_eq_Ico,
        Finset.sum_Ico_add' R 0 N 1]
      rfl
    · exact fun b hb => Set.indicator_of_notMem
        (show b ∉ {i | i ∈ Set.Icc 1 N} from fun h => hb (Finset.mem_Icc.mpr h)) _
  have hd := hT.trans (hdrug _ (fun k => (fun t => realOf (Get _ _ t)) (ago _ _ k)) (hN ▸ by norm_num))
  refine ⟨⟨hH, hE, hT, hle⟩, ?_⟩
  -- total is the last hour's drug, the limit read the one now, and the factor 0.95
  refine le_of_eq_of_le (congrArg₂ (· * ·) (Eq.trans hLim (Eq.symm hMax)) hNear)
    (le_of_le_of_eq hG ?_)
  exact hd

/-- Max_Drug_Per_Hour_Watcher.i: <<P>> -> <<M(near_max_drug_per_hour)>> for output on event port near_max_drug_per_hour (SendEventPort) in near_max.2

`P implies Q` at every instant `now`.

```
From: Max_Drug_Per_Hour_Watcher.i::near_max.2
By: SendEventPort
P [185] << WINDOW(1) and PATIENT_NEAR_MAX_DRUG_PER_HOUR() >>
S [187] ->
Q [28] << PATIENT_NEAR_MAX_DRUG_PER_HOUR() >>
``` -/
theorem «near_max.2.1» : holds (cond% << near_max_2_1 :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    ((((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))
      and (((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) *
      realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]])))
    implies
    ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) *
      realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the port's guaranty, what the assignment's outline ends with
  exact hP.2

/-- Max_Drug_Per_Hour_Watcher.i: <<P and near_max_drug_per_hour@now and Occurs(near_max_drug_per_hour,now)>> -> <<Q>> for output on event port near_max_drug_per_hour (SendEventPort) in near_max.2

`P implies Q` at every instant `now`.

```
From: Max_Drug_Per_Hour_Watcher.i::near_max.2
By: SendEventPort
P [185] << (WINDOW(1) and PATIENT_NEAR_MAX_DRUG_PER_HOUR())
           and near_max_drug_per_hour@now
           and Occurs(near_max_drug_per_hour,now) >>
S [187] ->
Q [147] << WINDOW(1) >>
``` -/
theorem «near_max.2.2» : holds (cond% << near_max_2_2 : near_max_drug_per_hour~Occurrence :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    (((((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))
      and (((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) *
      realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]))) and near_max_drug_per_hour@now
      and Occurs(near_max_drug_per_hour,now))
    implies
    (((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <=
      valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1.1

/-- Max_Drug_Per_Hour_Watcher.i: <<M(check_near) and x>> -> <<M(sample)>> for below_near: check_near-[x]->sample{}

`P implies Q` at every instant `now`.

```
P [145] << WINDOW(1)
           and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) <
               realOf(I[[max_drug_per_hour::itm::value,now]]) * 0.95) >>
S [192] ->
Q [147] << WINDOW(1) >>
``` -/
theorem below_near : holds (cond% << below_near :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    ((((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) < realOf(I[[max_drug_per_hour::itm::value,now]]) * 0.95))
    implies
    (((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <=
      valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1

/-- Max_Drug_Per_Hour_Watcher.i: <<P>> -> <<Q[total := total + infusion_flow_rate.itm.value * 1 [SI::s]]>> for assignment (Assignment, wp) in fill.1

`P implies Q` at every instant `now`.

```
From: Max_Drug_Per_Hour_Watcher.i::fill.1
By: Assignment
P [147] << WINDOW(1)
           and (I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] < 3600) >>
S [203] ->
Q [204] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and ((realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) +
               realOf(I[[infusion_flow_rate::itm::value,now]])) =
               (sumof s~Nat in 0 .. (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
               (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
               and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
``` -/
theorem «fill.1.1» : holds (cond% << fill_1_1 :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    ((((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))
      and (I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] < 3600))
    implies
    ((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and ((realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) + realOf(I[[infusion_flow_rate::itm::value,now]])) =
      (sumof s~Nat in 0 .. (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨hRate, -, -, -, ⟨m, k, hm, hk, h0k⟩, -, -, -, hSPH⟩ := hA
  obtain ⟨⟨hH, hE, hT, hle⟩, hG⟩ := hP
  have hN : _ = (3600 : ℕ) := (congrArg valNat hSPH).trans (valNat_ofInt 3600)
  unfold IsInt at hm hk
  have hk' := (congrArg valNat hk).trans (valNat_ofInt k)
  have hm0 : (0 : ℤ) = m := ofInt_injective hm
  have hlt : valNat _ < valNat _ := lt_of_lt_of_eq (show valNat _ < 3600 from by
    have h : IntLt (ofInt k) (ofInt 3600) := hk ▸ hG
    rw [hk']; have := intLt_ofInt.mp h; omega) (Eq.symm hN)
  refine ⟨hH, hE, ?_, hlt⟩
  have hsum : ∀ (n : ℕ) (f : ℕ → ℝ),
      (∑' a, {a | a ∈ Set.Icc 0 n}.indicator f a) = ∑ a ∈ Finset.range (n + 1), f a := by
    intro n f
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun a ha => Set.indicator_of_mem ?_ _
      exact ⟨Nat.zero_le _, Nat.le_of_lt_succ (Finset.mem_range.mp ha)⟩
    · exact fun b hb => Set.indicator_of_notMem
        (fun h => hb (Finset.mem_range.mpr (Nat.lt_succ_of_le h.2))) _
  -- the next hour's total:  this second's rate in, that of an hour ago out
  have hnext : ∀ (N : ℕ) (R : ℕ → ℝ), 1 ≤ N →
      (∑' s, {s | s ∈ Set.Icc 0 (N - 1)}.indicator (fun s => R (s + 1)) s) + R 0 - R N =
        ∑' s, {s | s ∈ Set.Icc 0 (N - 1)}.indicator (fun s => R (s + 0)) s := by
    intro N R h1
    rw [hsum, hsum, Nat.sub_add_cancel h1]
    have := (Finset.sum_range_succ R N).symm.trans (Finset.sum_range_succ' R N)
    simp only [Nat.add_zero]
    linarith
  refine Eq.trans ?_ (hnext _ (fun k => (fun t => realOf (Get _ _ t)) (ago _ _ k)) (hN ▸ by norm_num))
  -- the rate an hour ago was 0:  it is older than the first sample
  have h0 := (congrArg (fun k => (fun t => realOf (Get _ _ t)) (ago _ _ k)) (Nat.sub_add_cancel (Nat.one_le_of_lt hlt))).symm.trans
    (hE hlt (valNat _ - 1) (Nat.le_sub_one_of_lt hlt))
  exact (congrArg₂ (· + ·) hT hRate).trans (sub_eq_self.mpr h0).symm

/-- Max_Drug_Per_Hour_Watcher.i: <<P>> -> <<Q[drug_in_last_hour.itm.value := total]>> for assignment (Assignment, wp) in fill.2

`P implies Q` at every instant `now`.

```
From: Max_Drug_Per_Hour_Watcher.i::fill.2
By: Assignment
P [204] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
S [209] ->
Q [210] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
               and realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) =
               realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >>
``` -/
theorem «fill.2.1» : holds (cond% << fill_2_1 :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    (((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))
    implies
    ((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      and realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, rfl⟩

/-- Max_Drug_Per_Hour_Watcher.i: <<P>> -> <<V(drug_in_last_hour)>> for output on data port drug_in_last_hour (SendDataPort) in fill.3

`P implies Q` at every instant `now`.

```
From: Max_Drug_Per_Hour_Watcher.i::fill.3
By: SendDataPort
P [210] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
               and realOf(I[[drug_in_last_hour::itm::value,now]]) =
               realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >>
S [217] ->
Q [38] << (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) =
              (sumof s~Nat in 0 .. (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
              (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-s)))
              and (realOf(I[[drug_in_last_hour::itm::value,now]]) =
              realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]])) >>
``` -/
theorem «fill.3.1» : holds (cond% << fill_3_1 :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    (((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      and realOf(I[[drug_in_last_hour::itm::value,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
    implies
    ((realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-s))) and
      (realOf(I[[drug_in_last_hour::itm::value,now]]) = realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- DRUG_IN_LAST_HOUR is total, the last hour's samples';  the value put out is total
  exact ⟨hA.2.2.1.trans hP.2.2.1, hP.2.2.2.2.trans hA.2.2.1.symm⟩

/-- Max_Drug_Per_Hour_Watcher.i: <<P>> -> <<Q>> for output on data port drug_in_last_hour (SendDataPort) in fill.3

`P implies Q` at every instant `now`.

```
From: Max_Drug_Per_Hour_Watcher.i::fill.3
By: SendDataPort
P [210] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
               and realOf(I[[drug_in_last_hour::itm::value,now]]) =
               realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >>
S [217] ->
Q [218] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
``` -/
theorem «fill.3.2» : holds (cond% << fill_3_2 :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    (((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      and realOf(I[[drug_in_last_hour::itm::value,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
    implies
    ((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩

/-- Max_Drug_Per_Hour_Watcher.i: <<P>> -> <<Q[samples := (infusion_flow_rate.itm.value, samples)]>> for assignment (Assignment, wp) in fill.4

`P implies Q` at every instant `now`.

```
From: Max_Drug_Per_Hour_Watcher.i::fill.4
By: Assignment
P [218] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
S [223] ->
Q [224] << (forall s~Nat are
              s < (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) + 1)
                  implies (if (s + 1) = 1 then realOf(I[[infusion_flow_rate::itm::value,now]])
                  else realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#((s + 1) - 1))) =
                  (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0)))
                  and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
                  and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <
                  valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
``` -/
theorem «fill.4.1» : holds (cond% << fill_4_1 :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    (((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))
    implies
    ((forall s~Nat are s < (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) + 1)
      implies (if (s + 1) = 1 then realOf(I[[infusion_flow_rate::itm::value,now]])
      else realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#((s + 1) - 1))) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨hRate, -⟩ := hA
  obtain ⟨hH, hE, hT, hlt⟩ := hP
  refine ⟨fun s hs => ?_, hE, hT, hlt⟩
  rcases s with _ | s
  · -- the sample added now, the rate at this dispatch
    exact (ite_eq_left rfl).trans hRate
  · -- an older one, a position further back
    exact (ite_eq_right (show ¬ (s + 1 + 1 = 1) by omega)).trans (hH s (Nat.lt_of_succ_lt_succ hs))

/-- Max_Drug_Per_Hour_Watcher.i: <<P>> -> <<Q[num_samples := num_samples + 1]>> for assignment (Assignment, wp) in fill.5

`P implies Q` at every instant `now`.

```
From: Max_Drug_Per_Hour_Watcher.i::fill.5
By: Assignment
P [224] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) + 1, 0)
               and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
S [229] ->
Q [141] << (((forall s~Nat are
                s < valNat((I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] + 1))
                    implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
                    (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0)))
                    and (valNat((I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] + 1)) <
                    valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) implies (forall s~Nat are
                          valNat((I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] + 1)) <= s
                              implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0)) =
                              0)) and TOTAL(0) and
                              valNat((I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] + 1)) <=
                              valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))) >>
``` -/
theorem «fill.5.1» : holds (cond% << fill_5_1 :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    (((forall s~Nat are s < (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) + 1)
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))
    implies
    ((((forall s~Nat are s < valNat((I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] + 1))
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0)))
      and (valNat((I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] + 1)) <
      valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) implies
      (forall s~Nat are valNat((I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] + 1)) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat((I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] + 1)) <=
      valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨hRate, -, -, -, ⟨m, k, hm, hk, h0k⟩, -, -, -, hSPH⟩ := hA
  obtain ⟨hH, hE, hT, hlt⟩ := hP
  unfold IsInt at hm hk
  have hk' := (congrArg valNat hk).trans (valNat_ofInt k)
  have hm0 : (0 : ℤ) = m := ofInt_injective hm
  have hk1 : valNat (_ + 1) = valNat _ + 1 := (congrArg (fun a => valNat (a + 1)) hk).trans
    (((congrArg valNat (ofInt_add k 1)).trans (valNat_ofInt _)).trans
      ((show (k + 1).toNat = k.toNat + 1 by omega).trans (congrArg (· + 1) hk'.symm)))
  refine ⟨fun s hs => hH s (lt_of_lt_of_eq hs hk1), fun _ s hs => ?_, hT, le_of_eq_of_le hk1 hlt⟩
  -- the earlier rates, one of them now a sample
  have hs' := le_of_eq_of_le hk1.symm hs
  obtain ⟨s, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  exact hE hlt s (Nat.le_of_succ_le_succ hs')

/-- Max_Drug_Per_Hour_Watcher.i: <<P>> -> <<Q[total := total + infusion_flow_rate.itm.value * 1 [SI::s] - samples#(num_samples) * 1 [SI::s]]>> for assignment (Assignment, wp) in slide.1

`P implies Q` at every instant `now`.

```
From: Max_Drug_Per_Hour_Watcher.i::slide.1
By: Assignment
P [147] << WINDOW(1)
           and (I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] = 3600) >>
S [239] ->
Q [240] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and (((realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) +
               realOf(I[[infusion_flow_rate::itm::value,now]])) -
 realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]))))
               = (sumof s~Nat in 0 .. (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
               (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
               and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) =
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
``` -/
theorem «slide.1.1» : holds (cond% << slide_1_1 :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    ((((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))
      and (I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] = 3600))
    implies
    ((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (((realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) + realOf(I[[infusion_flow_rate::itm::value,now]])) -
      realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])))) =
      (sumof s~Nat in 0 .. (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) = valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨hRate, -, -, -, ⟨m, k, hm, hk, h0k⟩, -, -, -, hSPH⟩ := hA
  obtain ⟨⟨hH, hE, hT, hle⟩, hG⟩ := hP
  have hN : _ = (3600 : ℕ) := (congrArg valNat hSPH).trans (valNat_ofInt 3600)
  unfold IsInt at hm hk
  have hk' := (congrArg valNat hk).trans (valNat_ofInt k)
  have hm0 : (0 : ℤ) = m := ofInt_injective hm
  have hsum : ∀ (n : ℕ) (f : ℕ → ℝ),
      (∑' a, {a | a ∈ Set.Icc 0 n}.indicator f a) = ∑ a ∈ Finset.range (n + 1), f a := by
    intro n f
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun a ha => Set.indicator_of_mem ?_ _
      exact ⟨Nat.zero_le _, Nat.le_of_lt_succ (Finset.mem_range.mp ha)⟩
    · exact fun b hb => Set.indicator_of_notMem
        (fun h => hb (Finset.mem_range.mpr (Nat.lt_succ_of_le h.2))) _
  -- the next hour's total:  this second's rate in, that of an hour ago out
  have hnext : ∀ (N : ℕ) (R : ℕ → ℝ), 1 ≤ N →
      (∑' s, {s | s ∈ Set.Icc 0 (N - 1)}.indicator (fun s => R (s + 1)) s) + R 0 - R N =
        ∑' s, {s | s ∈ Set.Icc 0 (N - 1)}.indicator (fun s => R (s + 0)) s := by
    intro N R h1
    rw [hsum, hsum, Nat.sub_add_cancel h1]
    have := (Finset.sum_range_succ R N).symm.trans (Finset.sum_range_succ' R N)
    simp only [Nat.add_zero]
    linarith
  have hn : valNat _ = valNat _ := ((congrArg valNat hG).trans (valNat_ofInt 3600)).trans hN.symm
  refine ⟨hH, ?_, hn⟩
  refine Eq.trans ?_ (hnext _ (fun k => (fun t => realOf (Get _ _ t)) (ago _ _ k)) (hN ▸ by norm_num))
  -- the oldest sample is the rate an hour ago
  have h1 : 1 ≤ valNat _ := (hn.trans hN) ▸ (by norm_num : 1 ≤ 3600)
  have hold := hH (valNat _ - 1) (Nat.sub_lt h1 Nat.one_pos)
  rw [Nat.sub_add_cancel h1] at hold
  exact congrArg₂ (· - ·) (congrArg₂ (· + ·) hT hRate) (Eq.trans hold (congrArg (fun k => (fun t => realOf (Get _ _ t)) (ago _ _ k)) hn))

/-- Max_Drug_Per_Hour_Watcher.i: <<P>> -> <<Q[drug_in_last_hour.itm.value := total]>> for assignment (Assignment, wp) in slide.2

`P implies Q` at every instant `now`.

```
From: Max_Drug_Per_Hour_Watcher.i::slide.2
By: Assignment
P [240] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0)
               and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) =
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
S [244] ->
Q [245] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0)
               and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) =
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
               and realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) =
               realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >>
``` -/
theorem «slide.2.1» : holds (cond% << slide_2_1 :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    (((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) = valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))
    implies
    ((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) = valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      and realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1, hP.2.1, hP.2.2, rfl⟩

/-- Max_Drug_Per_Hour_Watcher.i: <<P>> -> <<V(drug_in_last_hour)>> for output on data port drug_in_last_hour (SendDataPort) in slide.3

`P implies Q` at every instant `now`.

```
From: Max_Drug_Per_Hour_Watcher.i::slide.3
By: SendDataPort
P [245] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0)
               and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) =
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
               and realOf(I[[drug_in_last_hour::itm::value,now]]) =
               realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >>
S [251] ->
Q [38] << (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) =
              (sumof s~Nat in 0 .. (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
              (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-s)))
              and (realOf(I[[drug_in_last_hour::itm::value,now]]) =
              realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]])) >>
``` -/
theorem «slide.3.1» : holds (cond% << slide_3_1 :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    (((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) = valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      and realOf(I[[drug_in_last_hour::itm::value,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
    implies
    ((realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-s))) and
      (realOf(I[[drug_in_last_hour::itm::value,now]]) = realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- as fill.3.1
  exact ⟨hA.2.2.1.trans hP.2.1, hP.2.2.2.trans hA.2.2.1.symm⟩

/-- Max_Drug_Per_Hour_Watcher.i: <<P>> -> <<Q>> for output on data port drug_in_last_hour (SendDataPort) in slide.3

`P implies Q` at every instant `now`.

```
From: Max_Drug_Per_Hour_Watcher.i::slide.3
By: SendDataPort
P [245] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0)
               and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) =
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
               and realOf(I[[drug_in_last_hour::itm::value,now]]) =
               realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >>
S [251] ->
Q [252] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0)
               and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) =
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
``` -/
theorem «slide.3.2» : holds (cond% << slide_3_2 :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    (((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) = valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      and realOf(I[[drug_in_last_hour::itm::value,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
    implies
    ((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) = valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1, hP.2.1, hP.2.2.1⟩

/-- Max_Drug_Per_Hour_Watcher.i: <<P>> -> <<Q[samples := (infusion_flow_rate.itm.value, subsequence(samples, 1, (num_samples - 1) as Positive))]>> for assignment (Assignment, wp) in slide.4

`P implies Q` at every instant `now`.

```
From: Max_Drug_Per_Hour_Watcher.i::slide.4
By: Assignment
P [252] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0)
               and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) =
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
S [256] ->
Q [141] << (((forall s~Nat are
                s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
                    implies (if (s + 1) = 1 then realOf(I[[infusion_flow_rate::itm::value,now]])
                    else (if (s + 1) - 1 <= valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] -
                    1) then realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#((s + 1) - 1))
                    else realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(0)))) =
                    (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0)))
                    and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 0)
                    and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <=
                    valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))) >>
``` -/
theorem «slide.4.1» : holds (cond% << slide_4_1 :  :
    ((realOf(I[[infusion_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^0)
      and (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]) =
      (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0) and
      (realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]]) = realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]))
      and ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      implies I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true)
      and (0 <= I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = ((if
      (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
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
      (realOf(I[[max_drug_per_hour::itm::value,now]]) = (realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))^0)
      and (realOf(I[[iPCA_Properties::Near_Max_Drug_Per_Hour_Factor,now]]) = 0.95)
      and (I[[iPCA_Properties::Samples_Per_Hour,now]] = 3600))
    implies
    (((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(s + 1)) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 1)))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) = valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))
    implies
    ((((forall s~Nat are s < valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]])
      implies (if (s + 1) = 1 then realOf(I[[infusion_flow_rate::itm::value,now]])
      else (if (s + 1) - 1 <= valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] - 1)
      then realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#((s + 1) - 1))
      else realOf(I[[Max_Drug_Per_Hour_Watcher::samples,now]]#(0)))) =
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0)))
      and (valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) < valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      implies (forall s~Nat are valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <= s
      implies (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0)) = 0))
      and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) = (sumof s~Nat in 0 ..
      (valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) - 1) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-(s + 0))))
      and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <=
      valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨hRate, -, -, -, ⟨m, k, hm, hk, h0k⟩, -, -, -, hSPH⟩ := hA
  obtain ⟨hH, hT, hn⟩ := hP
  unfold IsInt at hm hk
  have hk' := (congrArg valNat hk).trans (valNat_ofInt k)
  have hm0 : (0 : ℤ) = m := ofInt_injective hm
  refine ⟨fun s hs => ?_, fun h => absurd hn (Nat.ne_of_lt h), hT, le_of_eq hn⟩
  rcases s with _ | s
  · -- the sample added now, the rate at this dispatch
    exact (ite_eq_left rfl).trans hRate
  · -- an older one, a position further back, the oldest left out
    refine (ite_eq_right (show ¬ (s + 1 + 1 = 1) by omega)).trans ((ite_eq_left ?_).trans
      (hH s (Nat.lt_of_succ_lt hs)))
    have hs' : s + 1 < k.toNat := lt_of_lt_of_eq hs hk'
    refine le_of_le_of_eq (show s + 1 + 1 - 1 ≤ (k - 1).toNat by omega) (Eq.symm ?_)
    exact (congrArg (fun a => valNat (a - 1)) hk).trans
      ((congrArg valNat (ofInt_sub k 1)).trans (valNat_ofInt _))

end MDW_2.Max_Drug_Per_Hour_Watcher.i
