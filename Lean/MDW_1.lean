import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# MDW_1:  MDW_0.po with successions reduced

Generated from `MDW_1.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace MDW_1.Max_Drug_Per_Hour_Watcher.i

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

/-! ### Max_Drug_Per_Hour_Watcher.i::at_max.1

Max_Drug_Per_Hour_Watcher.i: <<P>> S1 <<Q1>> in sequential composition for at_max

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Max_Drug_Per_Hour_Watcher.i::at_max
By: reduce succession
P [143] << WINDOW(1)
           and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >=
               realOf(I[[max_drug_per_hour::itm::value,now]])) >>
S [165] assign at_max_drug_per_hour.itm.value := true
Q [166] << WINDOW(1) and PATIENT_AT_MAX_DRUG_PER_HOUR() >>
```

Reduced in `MDW_2` (its obligations derived from `Max_Drug_Per_Hour_Watcher.i::at_max.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `MDW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Max_Drug_Per_Hour_Watcher.i::at_max.2

Max_Drug_Per_Hour_Watcher.i: <<Q1>> S2 <<Q>> in sequential composition for at_max

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Max_Drug_Per_Hour_Watcher.i::at_max
By: reduce succession
P [166] << WINDOW(1) and PATIENT_AT_MAX_DRUG_PER_HOUR() >>
S [168] send at_max_drug_per_hour.itm via at_max_drug_per_hour
Q [145] << WINDOW(1) >>
```

Reduced in `MDW_2` (its obligations derived from `Max_Drug_Per_Hour_Watcher.i::at_max.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `MDW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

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

/-! ### Max_Drug_Per_Hour_Watcher.i::near_max.1

Max_Drug_Per_Hour_Watcher.i: <<P>> S1 <<Q1>> in sequential composition for near_max

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Max_Drug_Per_Hour_Watcher.i::near_max
By: reduce succession
P [145] << WINDOW(1)
           and (realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >=
               realOf(I[[max_drug_per_hour::itm::value,now]]) * 0.95) >>
S [184] assign near_max_drug_per_hour.itm.value := true
Q [185] << WINDOW(1) and PATIENT_NEAR_MAX_DRUG_PER_HOUR() >>
```

Reduced in `MDW_2` (its obligations derived from `Max_Drug_Per_Hour_Watcher.i::near_max.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `MDW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Max_Drug_Per_Hour_Watcher.i::near_max.2

Max_Drug_Per_Hour_Watcher.i: <<Q1>> S2 <<Q>> in sequential composition for near_max

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Max_Drug_Per_Hour_Watcher.i::near_max
By: reduce succession
P [185] << WINDOW(1) and PATIENT_NEAR_MAX_DRUG_PER_HOUR() >>
S [187] send near_max_drug_per_hour.itm via near_max_drug_per_hour
Q [147] << WINDOW(1) >>
```

Reduced in `MDW_2` (its obligations derived from `Max_Drug_Per_Hour_Watcher.i::near_max.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `MDW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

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

/-! ### Max_Drug_Per_Hour_Watcher.i::fill.1

Max_Drug_Per_Hour_Watcher.i: <<P>> S1 <<Q1>> in sequential composition for fill

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Max_Drug_Per_Hour_Watcher.i::fill
By: reduce succession
P [147] << WINDOW(1)
           and (I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] < 3600) >>
S [203] assign total := total + infusion_flow_rate.itm.value * 1 [SI::s]
Q [204] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
```

Reduced in `MDW_2` (its obligations derived from `Max_Drug_Per_Hour_Watcher.i::fill.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `MDW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Max_Drug_Per_Hour_Watcher.i::fill.2

Max_Drug_Per_Hour_Watcher.i: <<Q1>> S2 <<Q2>> in sequential composition for fill

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Max_Drug_Per_Hour_Watcher.i::fill
By: reduce succession
P [204] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
S [209] assign drug_in_last_hour.itm.value := total
Q [210] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
               and realOf(I[[drug_in_last_hour::itm::value,now]]) =
               realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >>
```

Reduced in `MDW_2` (its obligations derived from `Max_Drug_Per_Hour_Watcher.i::fill.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `MDW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Max_Drug_Per_Hour_Watcher.i::fill.3

Max_Drug_Per_Hour_Watcher.i: <<Q2>> S3 <<Q3>> in sequential composition for fill

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Max_Drug_Per_Hour_Watcher.i::fill
By: reduce succession
P [210] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
               and realOf(I[[drug_in_last_hour::itm::value,now]]) =
               realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >>
S [217] send drug_in_last_hour.itm via drug_in_last_hour
Q [218] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
```

Reduced in `MDW_2` (its obligations derived from `Max_Drug_Per_Hour_Watcher.i::fill.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `MDW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Max_Drug_Per_Hour_Watcher.i::fill.4

Max_Drug_Per_Hour_Watcher.i: <<Q3>> S4 <<Q4>> in sequential composition for fill

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Max_Drug_Per_Hour_Watcher.i::fill
By: reduce succession
P [218] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
S [223] assign samples := (infusion_flow_rate.itm.value, samples)
Q [224] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) + 1, 0)
               and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
```

Reduced in `MDW_2` (its obligations derived from `Max_Drug_Per_Hour_Watcher.i::fill.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `MDW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Max_Drug_Per_Hour_Watcher.i::fill.5

Max_Drug_Per_Hour_Watcher.i: <<Q4>> S5 <<Q>> in sequential composition for fill

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Max_Drug_Per_Hour_Watcher.i::fill
By: reduce succession
P [224] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) + 1, 0)
               and NONE_BEFORE(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1)
               and TOTAL(0) and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) <
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
S [229] assign num_samples := num_samples + 1
Q [141] << LAST_HOUR() >>
```

Reduced in `MDW_2` (its obligations derived from `Max_Drug_Per_Hour_Watcher.i::fill.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `MDW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Max_Drug_Per_Hour_Watcher.i::slide.1

Max_Drug_Per_Hour_Watcher.i: <<P>> S1 <<Q1>> in sequential composition for slide

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Max_Drug_Per_Hour_Watcher.i::slide
By: reduce succession
P [147] << WINDOW(1)
           and (I[[Max_Drug_Per_Hour_Watcher::num_samples,now]] = 3600) >>
S [239] assign total := total + infusion_flow_rate.itm.value * 1 [SI::s] - samples#(num_samples) * 1 [SI::s]
Q [240] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0)
               and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) =
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
```

Reduced in `MDW_2` (its obligations derived from `Max_Drug_Per_Hour_Watcher.i::slide.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `MDW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Max_Drug_Per_Hour_Watcher.i::slide.2

Max_Drug_Per_Hour_Watcher.i: <<Q1>> S2 <<Q2>> in sequential composition for slide

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Max_Drug_Per_Hour_Watcher.i::slide
By: reduce succession
P [240] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0)
               and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) =
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
S [244] assign drug_in_last_hour.itm.value := total
Q [245] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0)
               and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) =
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
               and realOf(I[[drug_in_last_hour::itm::value,now]]) =
               realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >>
```

Reduced in `MDW_2` (its obligations derived from `Max_Drug_Per_Hour_Watcher.i::slide.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `MDW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Max_Drug_Per_Hour_Watcher.i::slide.3

Max_Drug_Per_Hour_Watcher.i: <<Q2>> S3 <<Q3>> in sequential composition for slide

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Max_Drug_Per_Hour_Watcher.i::slide
By: reduce succession
P [245] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0)
               and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) =
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
               and realOf(I[[drug_in_last_hour::itm::value,now]]) =
               realOf(I[[Max_Drug_Per_Hour_Watcher::total,now]]) >>
S [251] send drug_in_last_hour.itm via drug_in_last_hour
Q [252] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0)
               and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) =
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
```

Reduced in `MDW_2` (its obligations derived from `Max_Drug_Per_Hour_Watcher.i::slide.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `MDW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Max_Drug_Per_Hour_Watcher.i::slide.4

Max_Drug_Per_Hour_Watcher.i: <<Q3>> S4 <<Q>> in sequential composition for slide

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Max_Drug_Per_Hour_Watcher.i::slide
By: reduce succession
P [252] << HOLD(valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]), 1) and TOTAL(0)
               and valNat(I[[Max_Drug_Per_Hour_Watcher::num_samples,now]]) =
               valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) >>
S [256] assign samples := (infusion_flow_rate.itm.value,
          subsequence(samples, 1, (num_samples - 1) as Positive))
Q [141] << LAST_HOUR() >>
```

Reduced in `MDW_2` (its obligations derived from `Max_Drug_Per_Hour_Watcher.i::slide.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `MDW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end MDW_1.Max_Drug_Per_Hour_Watcher.i
