import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# PCA_2:  PCA_1.po with atomic actions reduced

Generated from `PCA_2.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace PCA_2.Rate_Controller.i

/-- Rate_Controller.i: Serban's Theorem:  disjunction of execute conditions leaving state CheckPBR, <<M(CheckPBR)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [231] << RxOKAY() >>
S [230] ->
Q [271] << ((realOf(I[[patient_bolus_rate::itm::value,now]]) <= 0.0)
               or (realOf(I[[square_bolus_rate::itm::value,now]]) <= 0.0))
           or ((realOf(I[[patient_bolus_rate::itm::value,now]]) > 0.0)
               and (realOf(I[[square_bolus_rate::itm::value,now]]) > 0.0)) >>
``` -/
theorem CheckPBR_serban (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << CheckPBR_serban : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true))
    implies
    (((realOf(I[[patient_bolus_rate::itm::value,now]]) <= 0.0)
      or (realOf(I[[square_bolus_rate::itm::value,now]]) <= 0.0))
      or ((realOf(I[[patient_bolus_rate::itm::value,now]]) > 0.0)
      and (realOf(I[[square_bolus_rate::itm::value,now]]) > 0.0)))) >>) := by
  simp only [holds, id]; intros
  -- patient_bolus_rate and square_bolus_rate are reals:  either one is not positive, or both are
  have key : ∀ a b : ℝ, (a ≤ 0.0 ∨ b ≤ 0.0) ∨ (0.0 < a ∧ 0.0 < b) := by
    intro a b
    rcases le_or_gt a 0.0 with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_or_gt b 0.0 with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr ⟨h, h'⟩
  exact key _ _

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port begin_infusion (Accept) in rxo.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::rxo.1
By: Accept
P [260] << (begin_infusion@now and (exists v~Item that
                                      v in I[[begin_infusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(WaitForRx) ., now are
                  not (begin_infusion@u and (exists v~Item that
                                               v in
                                                  I[[begin_infusion::incomingBuffer::elements,u]])))
                                                   >>
S [265] ->
Q [266] << begin_infusion@now >>
``` -/
theorem «rxo.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << rxo_1_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour,WaitForRx~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((begin_infusion@now and (exists v~Item that v in I[[begin_infusion::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(WaitForRx) ., now are not (begin_infusion@u
      and (exists v~Item that v in I[[begin_infusion::incomingBuffer::elements,u]]))))
    implies
    (begin_infusion@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<Q1>> -> <<Q>> in sequential composition for rxo

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::rxo
By: reduce succession
P [266] << begin_infusion@now >>
S [267] ->
Q [231] << RxOKAY() >>
``` -/
theorem «rxo.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << rxo_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((begin_infusion@now)
    implies
    ((I[[iPCA_Assertions::RxOKAY,now]] = true))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[pb_duration := 3600.0 * vtbi.itm.value / patient_bolus_rate.itm.value]>> for assignment (Assignment, wp) in pbrok.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::pbrok.1
By: Assignment
P [231] << RxOKAY()
           and ((realOf(I[[patient_bolus_rate::itm::value,now]]) > 0.0)
               and (realOf(I[[square_bolus_rate::itm::value,now]]) > 0.0)) >>
S [281] ->
Q [282] << RxOKAY() and (((3600.0 * realOf(I[[vtbi::itm::value,now]])) /
               realOf(I[[patient_bolus_rate::itm::value,now]])) = 3600 *
               realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
               realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
               and realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) > 0 >>
``` -/
theorem «pbrok.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pbrok_1_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and ((realOf(I[[patient_bolus_rate::itm::value,now]]) > 0.0)
      and (realOf(I[[square_bolus_rate::itm::value,now]]) > 0.0)))
    implies
    ((I[[iPCA_Assertions::RxOKAY,now]] = true) and (((3600.0 * realOf(I[[vtbi::itm::value,now]])) /
      realOf(I[[patient_bolus_rate::itm::value,now]])) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) >
      0)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the ghosts are the ports' values (the part's assumptions):  pb_duration's new value is
  -- 3600 * vtbi / patient_bolus_rate, PB_DURATION_A;  square_bolus_rate > 0 is the guard's
  obtain ⟨-, -, -, -, -, hPBR, hSBR, -, hVTBI, -⟩ := hA
  obtain ⟨hR, -, hs⟩ := hP
  have hPBR' : _ = _ := hPBR
  have hSBR' : _ = _ := hSBR
  have hVTBI' : _ = _ := hVTBI
  refine ⟨hR, ?_, ?_⟩
  · show _ = _
    rw [hVTBI', hPBR']; norm_num
  · show _ < _
    rw [hSBR']; norm_num at hs ⊢; exact hs

/-- Rate_Controller.i: <<P>> -> <<Q[square_duration := 3600.0 * vtbi.itm.value / square_bolus_rate.itm.value]>> for assignment (Assignment, wp) in pbrok.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::pbrok.2
By: Assignment
P [282] << RxOKAY() and PB_DURATION_A() and realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) > 0
               >>
S [284] ->
Q [285] << RxOKAY() and PB_DURATION_A() and (((3600.0 * realOf(I[[vtbi::itm::value,now]])) /
               realOf(I[[square_bolus_rate::itm::value,now]])) = 3600 *
               realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
               realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])) >>
``` -/
theorem «pbrok.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pbrok_2_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) > 0)
    implies
    ((I[[iPCA_Assertions::RxOKAY,now]] = true) and (realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (((3600.0 * realOf(I[[vtbi::itm::value,now]])) / realOf(I[[square_bolus_rate::itm::value,now]])) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- as pbrok.1.1:  square_duration's new value is 3600 * vtbi / square_bolus_rate,
  -- SQUARE_DURATION_A
  obtain ⟨-, -, -, -, -, -, hSBR, -, hVTBI, -⟩ := hA
  obtain ⟨hR, hPB, -⟩ := hP
  have hSBR' : _ = _ := hSBR
  have hVTBI' : _ = _ := hVTBI
  refine ⟨hR, hPB, ?_⟩
  show _ = _
  rw [hVTBI', hSBR']; norm_num

/-- Rate_Controller.i: <<Q2>> -> <<Q>> in sequential composition for pbrok

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::pbrok
By: reduce succession
P [285] << RxOKAY() and PB_DURATION_A() and SQUARE_DURATION_A() >>
S [287] ->
Q [233] << RxOKAY() and DURATIONS() >>
``` -/
theorem «pbrok.3» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pbrok_3 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))
    implies
    ((I[[iPCA_Assertions::RxOKAY,now]] = true) and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port begin_priming (Accept) in rxpri.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::rxpri.1
By: Accept
P [233] << (RxOKAY() and DURATIONS())
           and (begin_priming@now and (exists v~Item that
                                         v in I[[begin_priming::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(RxApproved) ., now are
                  not (begin_priming@u and (exists v~Item that
                                              v in I[[begin_priming::incomingBuffer::elements,u]])))
                                                  >>
S [296] ->
Q [297] << RxOKAY() and DURATIONS() and begin_priming@now >>
``` -/
theorem «rxpri.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << rxpri_1_1 : begin_infusion,begin_priming,patient_request_not_too_soon,at_max_drug_per_hour,RxApproved~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[iPCA_Assertions::RxOKAY,now]] = true) and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (begin_priming@now and (exists v~Item that v in I[[begin_priming::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(RxApproved) ., now are not
      (begin_priming@u and (exists v~Item that v in I[[begin_priming::incomingBuffer::elements,u]]))))
    implies
    ((I[[iPCA_Assertions::RxOKAY,now]] = true) and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and begin_priming@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::StartPriming]>> for assignment (Assignment, wp) in rxpri.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::rxpri.2
By: Assignment
P [297] << RxOKAY() and DURATIONS() and begin_priming@now >>
S [298] ->
Q [299] << begin_priming@now and RxOKAY() and (LastAction::StartPriming) = LastAction::StartPriming
               and DURATIONS() >>
``` -/
theorem «rxpri.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << rxpri_2_1 : begin_infusion,begin_priming,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and begin_priming@now)
    implies
    (begin_priming@now and (I[[iPCA_Assertions::RxOKAY,now]] = true)
      and (LastAction::StartPriming) = LastAction::StartPriming
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := iPCA_Properties::Prime_Rate as iPCA_Types::FlowRate]>> for assignment (Assignment, wp) in rxpri.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::rxpri.3
By: Assignment
P [299] << begin_priming@now and RxOKAY() and I[[Rate_Controller::la,now]] =
               LastAction::StartPriming and DURATIONS() >>
S [301] ->
Q [302] << RxOKAY() and DURATIONS() and PRIME_RATE() and (600.0 = PUMP_RATE()) >>
``` -/
theorem «rxpri.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << rxpri_3_1 : begin_infusion,begin_priming,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((begin_priming@now and (I[[iPCA_Assertions::RxOKAY,now]] = true)
      and I[[Rate_Controller::la,now]] = LastAction::StartPriming
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[iPCA_Assertions::RxOKAY,now]] = true) and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming)
      and (600.0 = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in rxpri.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::rxpri.4
By: SendDataPort
P [302] << RxOKAY() and DURATIONS() and PRIME_RATE() and RATE_OUT() >>
S [303] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «rxpri.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << rxpri_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming)
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if
      (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in rxpri.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::rxpri.4
By: SendDataPort
P [302] << RxOKAY() and DURATIONS() and PRIME_RATE() and RATE_OUT() >>
S [303] ->
Q [235] << PRIME_RATE() and DURATIONS() >>
``` -/
theorem «rxpri.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << rxpri_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming)
      and (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if
      (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port end_priming (Accept) in prd_end_priming.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::prd_end_priming.1
By: Accept
P [235] << (PRIME_RATE() and DURATIONS())
           and (end_priming@now and (exists v~Item that
                                       v in I[[end_priming::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(Priming) ., now are
                  not ((end_priming@u and (exists v~Item that
                                             v in I[[end_priming::incomingBuffer::elements,u]]))
                                                 or TimedOut({begin_priming},6.0,u))) >>
S [313] ->
Q [314] << PRIME_RATE() and DURATIONS() and end_priming@now >>
``` -/
theorem «prd_end_priming.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << prd_end_priming_1_1 : begin_infusion,begin_priming,end_priming,patient_request_not_too_soon,at_max_drug_per_hour,Priming~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::StartPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (end_priming@now and (exists v~Item that v in I[[end_priming::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(Priming) ., now are not ((end_priming@u
      and (exists v~Item that v in I[[end_priming::incomingBuffer::elements,u]])) or TimedOut({begin_priming},6.0,u))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and end_priming@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::EndPriming]>> for assignment (Assignment, wp) in prd_end_priming.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::prd_end_priming.2
By: Assignment
P [314] << PRIME_RATE() and DURATIONS() and end_priming@now >>
S [316] ->
Q [317] << DURATIONS() and (LastAction::EndPriming) = LastAction::EndPriming >>
``` -/
theorem «prd_end_priming.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << prd_end_priming_2_1 : begin_infusion,end_priming,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and end_priming@now)
    implies
    (((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and (LastAction::EndPriming) = LastAction::EndPriming)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate]>> for assignment (Assignment, wp) in prd_end_priming.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::prd_end_priming.3
By: Assignment
P [317] << DURATIONS() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
S [319] ->
Q [320] << HALT() and DURATIONS() and (0.0 = PUMP_RATE()) >>
``` -/
theorem «prd_end_priming.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << prd_end_priming_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and I[[Rate_Controller::la,now]] = LastAction::EndPriming)
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (0.0 = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in prd_end_priming.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::prd_end_priming.4
By: SendDataPort
P [320] << HALT() and DURATIONS() and RATE_OUT() >>
S [321] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «prd_end_priming.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << prd_end_priming_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in prd_end_priming.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::prd_end_priming.4
By: SendDataPort
P [320] << HALT() and DURATIONS() and RATE_OUT() >>
S [321] ->
Q [237] << HALT() and DURATIONS() >>
``` -/
theorem «prd_end_priming.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << prd_end_priming_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::EndPriming]>> for assignment (Assignment, wp) in prd_timeout.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::prd_timeout.1
By: Assignment
P [235] << (PRIME_RATE() and DURATIONS())
           and TimedOut({begin_priming},6.0,now)
           and (forall u~Instant in birth(Priming) ., now are
                  not ((end_priming@u and (exists v~Item that
                                             v in I[[end_priming::incomingBuffer::elements,u]]))
                                                 or TimedOut({begin_priming},6.0,u))) >>
S [331] ->
Q [332] << DURATIONS() and (LastAction::EndPriming) = LastAction::EndPriming >>
``` -/
theorem «prd_timeout.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << prd_timeout_1_1 : begin_infusion,begin_priming,end_priming,patient_request_not_too_soon,at_max_drug_per_hour,Priming~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::StartPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and TimedOut({begin_priming},6.0,now)
      and (forall u~Instant in birth(Priming) ., now are not ((end_priming@u
      and (exists v~Item that v in I[[end_priming::incomingBuffer::elements,u]])) or TimedOut({begin_priming},6.0,u))))
    implies
    (((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and (LastAction::EndPriming) = LastAction::EndPriming)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate]>> for assignment (Assignment, wp) in prd_timeout.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::prd_timeout.2
By: Assignment
P [332] << DURATIONS() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
S [334] ->
Q [335] << HALT() and DURATIONS() and (0.0 = PUMP_RATE()) >>
``` -/
theorem «prd_timeout.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << prd_timeout_2_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and I[[Rate_Controller::la,now]] = LastAction::EndPriming)
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (0.0 = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in prd_timeout.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::prd_timeout.3
By: SendDataPort
P [335] << HALT() and DURATIONS() and RATE_OUT() >>
S [336] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «prd_timeout.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << prd_timeout_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in prd_timeout.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::prd_timeout.3
By: SendDataPort
P [335] << HALT() and DURATIONS() and RATE_OUT() >>
S [336] ->
Q [237] << HALT() and DURATIONS() >>
``` -/
theorem «prd_timeout.3.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << prd_timeout_3_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port begin_priming (Accept) in pri.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::pri.1
By: Accept
P [237] << (HALT() and DURATIONS())
           and (begin_priming@now and (exists v~Item that
                                         v in I[[begin_priming::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(WaitForStart) ., now are
                  not ((begin_priming@u and (exists v~Item that
                                               v in I[[begin_priming::incomingBuffer::elements,u]]))
                                                   or (begin_infusion@u and (exists v~Item that
                                                         v in
                                                 I[[begin_infusion::incomingBuffer::elements,u]]))))
                                                             >>
S [346] ->
Q [347] << HALT() and DURATIONS() and begin_priming@now >>
``` -/
theorem «pri.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pri_1_1 : begin_infusion,begin_priming,patient_request_not_too_soon,at_max_drug_per_hour,WaitForStart~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (begin_priming@now and (exists v~Item that v in I[[begin_priming::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(WaitForStart) ., now are not
      ((begin_priming@u and (exists v~Item that v in I[[begin_priming::incomingBuffer::elements,u]]))
      or (begin_infusion@u and (exists v~Item that v in I[[begin_infusion::incomingBuffer::elements,u]])))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and begin_priming@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::StartPriming]>> for assignment (Assignment, wp) in pri.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::pri.2
By: Assignment
P [347] << HALT() and DURATIONS() and begin_priming@now >>
S [348] ->
Q [349] << begin_priming@now and DURATIONS() and (LastAction::StartPriming) =
               LastAction::StartPriming >>
``` -/
theorem «pri.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pri_2_1 : begin_infusion,begin_priming,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and begin_priming@now)
    implies
    (begin_priming@now and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and (LastAction::StartPriming) =
      LastAction::StartPriming)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := iPCA_Properties::Prime_Rate as iPCA_Types::FlowRate]>> for assignment (Assignment, wp) in pri.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::pri.3
By: Assignment
P [349] << begin_priming@now and DURATIONS() and I[[Rate_Controller::la,now]] =
               LastAction::StartPriming >>
S [351] ->
Q [352] << PRIME_RATE() and DURATIONS() and (600.0 = PUMP_RATE()) >>
``` -/
theorem «pri.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pri_3_1 : begin_infusion,begin_priming,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((begin_priming@now and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and I[[Rate_Controller::la,now]] =
      LastAction::StartPriming)
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (600.0 = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in pri.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::pri.4
By: SendDataPort
P [352] << PRIME_RATE() and DURATIONS() and RATE_OUT() >>
S [353] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «pri.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pri_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in pri.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::pri.4
By: SendDataPort
P [352] << PRIME_RATE() and DURATIONS() and RATE_OUT() >>
S [353] ->
Q [235] << PRIME_RATE() and DURATIONS() >>
``` -/
theorem «pri.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pri_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port begin_infusion (Accept) in sap.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::sap.1
By: Accept
P [237] << (HALT() and DURATIONS())
           and (begin_infusion@now and (exists v~Item that
                                          v in I[[begin_infusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(WaitForStart) ., now are
                  not ((begin_priming@u and (exists v~Item that
                                               v in I[[begin_priming::incomingBuffer::elements,u]]))
                                                   or (begin_infusion@u and (exists v~Item that
                                                         v in
                                                 I[[begin_infusion::incomingBuffer::elements,u]]))))
                                                             >>
S [363] ->
Q [364] << HALT() and DURATIONS() and begin_infusion@now >>
``` -/
theorem «sap.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << sap_1_1 : begin_infusion,begin_priming,patient_request_not_too_soon,at_max_drug_per_hour,WaitForStart~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (begin_infusion@now and (exists v~Item that v in I[[begin_infusion::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(WaitForStart) ., now are not
      ((begin_priming@u and (exists v~Item that v in I[[begin_priming::incomingBuffer::elements,u]]))
      or (begin_infusion@u and (exists v~Item that v in I[[begin_infusion::incomingBuffer::elements,u]])))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and begin_infusion@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::StartButton]>> for assignment (Assignment, wp) in sap.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::sap.2
By: Assignment
P [364] << HALT() and DURATIONS() and begin_infusion@now >>
S [365] ->
Q [366] << (LastAction::StartButton) = LastAction::StartButton and RxOKAY() and DURATIONS() >>
``` -/
theorem «sap.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << sap_2_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and begin_infusion@now)
    implies
    ((LastAction::StartButton) = LastAction::StartButton and (I[[iPCA_Assertions::RxOKAY,now]] = true)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := basal_rate.itm.value]>> for assignment (Assignment, wp) in sap.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::sap.3
By: Assignment
P [366] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY() and DURATIONS() >>
S [368] ->
Q [369] << BASAL_RATE_A() and DURATIONS() and (realOf(I[[basal_rate::itm::value,now]]) =
               PUMP_RATE()) >>
``` -/
theorem «sap.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << sap_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartButton and (I[[iPCA_Assertions::RxOKAY,now]] = true)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[basal_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in sap.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::sap.4
By: SendDataPort
P [369] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
S [370] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «sap.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << sap_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in sap.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::sap.4
By: SendDataPort
P [369] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
S [370] ->
Q [239] << BASAL_RATE_A() and DURATIONS() >>
``` -/
theorem «sap.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << sap_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port patient_request_not_too_soon (Accept) in patient_button.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::patient_button.1
By: Accept
P [239] << (BASAL_RATE_A() and DURATIONS())
           and (patient_request_not_too_soon@now and (exists v~Item that
                 v in I[[patient_request_not_too_soon::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpBasalRate) ., now are
                  not ((patient_request_not_too_soon@u and (exists v~Item that
                        v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                            or (cp_clinician_request_bolus@u and (exists v~Item that
                                  v in I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))
                                      or (hw_detected_failure@u and (exists v~Item that
                                            v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                or
                                                (stop_pumping_completely@u and (exists v~Item that
                                                      v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                          or
                                                          (pump_at_KVO_rate@u
                                                          and (exists v~Item that
                                                                v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                                    >>
S [380] ->
Q [381] << BASAL_RATE_A() and DURATIONS() and patient_request_not_too_soon@now >>
``` -/
theorem «patient_button.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << patient_button_1_1 : begin_infusion,hw_detected_failure,stop_pumping_completely,pump_at_KVO_rate,patient_request_not_too_soon,cp_clinician_request_bolus,at_max_drug_per_hour,PumpBasalRate~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (patient_request_not_too_soon@now and (exists v~Item that v in
      I[[patient_request_not_too_soon::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(PumpBasalRate) ., now are not
      ((patient_request_not_too_soon@u and (exists v~Item that v in
      I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
      or (cp_clinician_request_bolus@u and (exists v~Item that v in
      I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))
      or (hw_detected_failure@u and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]])))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and patient_request_not_too_soon@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::PatientButton]>> for assignment (Assignment, wp) in patient_button.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::patient_button.2
By: Assignment
P [381] << BASAL_RATE_A() and DURATIONS() and patient_request_not_too_soon@now >>
S [383] ->
Q [384] << (LastAction::PatientButton) = LastAction::PatientButton and DURATIONS() >>
``` -/
theorem «patient_button.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << patient_button_2_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and patient_request_not_too_soon@now)
    implies
    ((LastAction::PatientButton) = LastAction::PatientButton and
      ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := patient_bolus_rate.itm.value]>> for assignment (Assignment, wp) in patient_button.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::patient_button.3
By: Assignment
P [384] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and DURATIONS() >>
S [386] ->
Q [387] << PB_RATE() and DURATIONS() and (realOf(I[[patient_bolus_rate::itm::value,now]]) =
               PUMP_RATE()) >>
``` -/
theorem «patient_button.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << patient_button_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::PatientButton
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[patient_bolus_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in patient_button.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::patient_button.4
By: SendDataPort
P [387] << PB_RATE() and DURATIONS() and RATE_OUT() >>
S [388] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «patient_button.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << patient_button_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in patient_button.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::patient_button.4
By: SendDataPort
P [387] << PB_RATE() and DURATIONS() and RATE_OUT() >>
S [388] ->
Q [241] << PB_RATE() and DURATIONS() >>
``` -/
theorem «patient_button.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << patient_button_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::ResumeBasal]>> for assignment (Assignment, wp) in vtbi_delivered.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::vtbi_delivered.1
By: Assignment
P [241] << (PB_RATE() and DURATIONS())
           and
          TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,now]]),now)
           and (forall u~Instant in birth(PumpPatientButtonVTBI) ., now are
                  not
             (TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,u]]),u)
                      or (hw_detected_failure@u and (exists v~Item that
                            v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                or (stop_pumping_completely@u and (exists v~Item that
                                      v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                          or (pump_at_KVO_rate@u and (exists v~Item that
                                                v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                    >>
S [398] ->
Q [399] << (LastAction::ResumeBasal) = LastAction::ResumeBasal and DURATIONS() >>
``` -/
theorem «vtbi_delivered.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << vtbi_delivered_1_1 : begin_infusion,hw_detected_failure,stop_pumping_completely,pump_at_KVO_rate,patient_request_not_too_soon,at_max_drug_per_hour,PumpPatientButtonVTBI~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,now]]),now)
      and (forall u~Instant in birth(PumpPatientButtonVTBI) ., now are not
      (TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,u]]),u)
      or (hw_detected_failure@u and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]])))))
    implies
    ((LastAction::ResumeBasal) = LastAction::ResumeBasal and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la's new value is ResumeBasal itself;  the durations are the dispatch's state assertion's
  exact ⟨rfl, hP.1.2⟩

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := basal_rate.itm.value]>> for assignment (Assignment, wp) in vtbi_delivered.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::vtbi_delivered.2
By: Assignment
P [399] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and DURATIONS() >>
S [401] ->
Q [402] << BASAL_RATE_A() and DURATIONS() and (realOf(I[[basal_rate::itm::value,now]]) =
               PUMP_RATE()) >>
``` -/
theorem «vtbi_delivered.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << vtbi_delivered_2_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and
      ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[basal_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in vtbi_delivered.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::vtbi_delivered.3
By: SendDataPort
P [402] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
S [403] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «vtbi_delivered.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << vtbi_delivered_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in vtbi_delivered.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::vtbi_delivered.3
By: SendDataPort
P [402] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
S [403] ->
Q [239] << BASAL_RATE_A() and DURATIONS() >>
``` -/
theorem «vtbi_delivered.3.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << vtbi_delivered_3_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port cp_clinician_request_bolus (Accept) in square_bolus.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::square_bolus.1
By: Accept
P [239] << (BASAL_RATE_A() and DURATIONS())
           and (cp_clinician_request_bolus@now and (exists v~Item that
                 v in I[[cp_clinician_request_bolus::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpBasalRate) ., now are
                  not ((patient_request_not_too_soon@u and (exists v~Item that
                        v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                            or (cp_clinician_request_bolus@u and (exists v~Item that
                                  v in I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))
                                      or (hw_detected_failure@u and (exists v~Item that
                                            v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                or
                                                (stop_pumping_completely@u and (exists v~Item that
                                                      v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                          or
                                                          (pump_at_KVO_rate@u
                                                          and (exists v~Item that
                                                                v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                                    >>
S [413] ->
Q [414] << BASAL_RATE_A() and DURATIONS() and cp_clinician_request_bolus@now >>
``` -/
theorem «square_bolus.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << square_bolus_1_1 : begin_infusion,hw_detected_failure,stop_pumping_completely,pump_at_KVO_rate,patient_request_not_too_soon,cp_clinician_request_bolus,at_max_drug_per_hour,PumpBasalRate~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (cp_clinician_request_bolus@now and (exists v~Item that v in
      I[[cp_clinician_request_bolus::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(PumpBasalRate) ., now are not
      ((patient_request_not_too_soon@u and (exists v~Item that v in
      I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
      or (cp_clinician_request_bolus@u and (exists v~Item that v in
      I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))
      or (hw_detected_failure@u and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]])))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and cp_clinician_request_bolus@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::StartSquareBolus]>> for assignment (Assignment, wp) in square_bolus.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::square_bolus.2
By: Assignment
P [414] << BASAL_RATE_A() and DURATIONS() and cp_clinician_request_bolus@now >>
S [416] ->
Q [417] << (LastAction::StartSquareBolus) = LastAction::StartSquareBolus and DURATIONS() >>
``` -/
theorem «square_bolus.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << square_bolus_2_1 : begin_infusion,patient_request_not_too_soon,cp_clinician_request_bolus,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and cp_clinician_request_bolus@now)
    implies
    ((LastAction::StartSquareBolus) = LastAction::StartSquareBolus
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := square_bolus_rate.itm.value]>> for assignment (Assignment, wp) in square_bolus.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::square_bolus.3
By: Assignment
P [417] << I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus and DURATIONS() >>
S [419] ->
Q [420] << CCB_RATE() and DURATIONS() and (realOf(I[[square_bolus_rate::itm::value,now]]) =
               PUMP_RATE()) >>
``` -/
theorem «square_bolus.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << square_bolus_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[square_bolus_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in square_bolus.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::square_bolus.4
By: SendDataPort
P [420] << CCB_RATE() and DURATIONS() and RATE_OUT() >>
S [421] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «square_bolus.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << square_bolus_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in square_bolus.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::square_bolus.4
By: SendDataPort
P [420] << CCB_RATE() and DURATIONS() and RATE_OUT() >>
S [421] ->
Q [243] << CCB_RATE() and DURATIONS() >>
``` -/
theorem «square_bolus.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << square_bolus_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::ResumeBasal]>> for assignment (Assignment, wp) in square_delivered.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::square_delivered.1
By: Assignment
P [243] << (CCB_RATE() and DURATIONS())
           and
        TimedOut({cp_clinician_request_bolus},realOf(I[[Rate_Controller::square_duration,now]]),now)
           and (forall u~Instant in birth(PumpCCBRate) ., now are
                  not
           (TimedOut({cp_clinician_request_bolus},realOf(I[[Rate_Controller::square_duration,u]]),u)
                      or (patient_request_not_too_soon@u and (exists v~Item that
                            v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                                or (hw_detected_failure@u and (exists v~Item that
                                      v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                          or (stop_pumping_completely@u and (exists v~Item that
                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                    or (pump_at_KVO_rate@u and (exists v~Item that
                                                          v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                              >>
S [431] ->
Q [432] << (LastAction::ResumeBasal) = LastAction::ResumeBasal and DURATIONS() >>
``` -/
theorem «square_delivered.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << square_delivered_1_1 : begin_infusion,hw_detected_failure,stop_pumping_completely,pump_at_KVO_rate,patient_request_not_too_soon,cp_clinician_request_bolus,at_max_drug_per_hour,PumpCCBRate~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      TimedOut({cp_clinician_request_bolus},realOf(I[[Rate_Controller::square_duration,now]]),now)
      and (forall u~Instant in birth(PumpCCBRate) ., now are not
      (TimedOut({cp_clinician_request_bolus},realOf(I[[Rate_Controller::square_duration,u]]),u)
      or (patient_request_not_too_soon@u and (exists v~Item that v in
      I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
      or (hw_detected_failure@u and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]])))))
    implies
    ((LastAction::ResumeBasal) = LastAction::ResumeBasal and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la's new value is ResumeBasal itself;  the durations are the dispatch's state assertion's
  exact ⟨rfl, hP.1.2⟩

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := basal_rate.itm.value]>> for assignment (Assignment, wp) in square_delivered.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::square_delivered.2
By: Assignment
P [432] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and DURATIONS() >>
S [434] ->
Q [435] << BASAL_RATE_A() and DURATIONS() and (realOf(I[[basal_rate::itm::value,now]]) =
               PUMP_RATE()) >>
``` -/
theorem «square_delivered.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << square_delivered_2_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and
      ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[basal_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in square_delivered.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::square_delivered.3
By: SendDataPort
P [435] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
S [436] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «square_delivered.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << square_delivered_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in square_delivered.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::square_delivered.3
By: SendDataPort
P [435] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
S [436] ->
Q [239] << BASAL_RATE_A() and DURATIONS() >>
``` -/
theorem «square_delivered.3.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << square_delivered_3_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port patient_request_not_too_soon (Accept) in pb_square.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::pb_square.1
By: Accept
P [243] << (CCB_RATE() and DURATIONS())
           and (patient_request_not_too_soon@now and (exists v~Item that
                 v in I[[patient_request_not_too_soon::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpCCBRate) ., now are
                  not
           (TimedOut({cp_clinician_request_bolus},realOf(I[[Rate_Controller::square_duration,u]]),u)
                      or (patient_request_not_too_soon@u and (exists v~Item that
                            v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                                or (hw_detected_failure@u and (exists v~Item that
                                      v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                          or (stop_pumping_completely@u and (exists v~Item that
                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                    or (pump_at_KVO_rate@u and (exists v~Item that
                                                          v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                              >>
S [446] ->
Q [447] << CCB_RATE() and DURATIONS() and patient_request_not_too_soon@now >>
``` -/
theorem «pb_square.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pb_square_1_1 : begin_infusion,hw_detected_failure,stop_pumping_completely,pump_at_KVO_rate,patient_request_not_too_soon,cp_clinician_request_bolus,at_max_drug_per_hour,PumpCCBRate~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (patient_request_not_too_soon@now and (exists v~Item that v in
      I[[patient_request_not_too_soon::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(PumpCCBRate) ., now are not
      (TimedOut({cp_clinician_request_bolus},realOf(I[[Rate_Controller::square_duration,u]]),u)
      or (patient_request_not_too_soon@u and (exists v~Item that v in
      I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
      or (hw_detected_failure@u and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]])))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and patient_request_not_too_soon@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::PatientButton]>> for assignment (Assignment, wp) in pb_square.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::pb_square.2
By: Assignment
P [447] << CCB_RATE() and DURATIONS() and patient_request_not_too_soon@now >>
S [449] ->
Q [450] << (LastAction::PatientButton) = LastAction::PatientButton and DURATIONS() >>
``` -/
theorem «pb_square.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pb_square_2_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and patient_request_not_too_soon@now)
    implies
    ((LastAction::PatientButton) = LastAction::PatientButton and
      ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := patient_bolus_rate.itm.value]>> for assignment (Assignment, wp) in pb_square.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::pb_square.3
By: Assignment
P [450] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and DURATIONS() >>
S [452] ->
Q [453] << PB_RATE() and DURATIONS() and (realOf(I[[patient_bolus_rate::itm::value,now]]) =
               PUMP_RATE()) >>
``` -/
theorem «pb_square.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pb_square_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::PatientButton
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[patient_bolus_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in pb_square.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::pb_square.4
By: SendDataPort
P [453] << PB_RATE() and DURATIONS() and RATE_OUT() >>
S [454] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «pb_square.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pb_square_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in pb_square.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::pb_square.4
By: SendDataPort
P [453] << PB_RATE() and DURATIONS() and RATE_OUT() >>
S [454] ->
Q [245] << PB_RATE() and DURATIONS() >>
``` -/
theorem «pb_square.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pb_square_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::ResumeSquareBolus]>> for assignment (Assignment, wp) in pb_square_delivered.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::pb_square_delivered.1
By: Assignment
P [245] << (PB_RATE() and DURATIONS())
           and
          TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,now]]),now)
           and (forall u~Instant in birth(ButtonDuringSquare) ., now are
                  not
             (TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,u]]),u)
                      or (hw_detected_failure@u and (exists v~Item that
                            v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                or (stop_pumping_completely@u and (exists v~Item that
                                      v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                          or (pump_at_KVO_rate@u and (exists v~Item that
                                                v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                    >>
S [464] ->
Q [465] << (LastAction::ResumeSquareBolus) = LastAction::ResumeSquareBolus and DURATIONS() >>
``` -/
theorem «pb_square_delivered.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pb_square_delivered_1_1 : begin_infusion,hw_detected_failure,stop_pumping_completely,pump_at_KVO_rate,patient_request_not_too_soon,at_max_drug_per_hour,ButtonDuringSquare~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,now]]),now)
      and (forall u~Instant in birth(ButtonDuringSquare) ., now are not
      (TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,u]]),u)
      or (hw_detected_failure@u and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]])))))
    implies
    ((LastAction::ResumeSquareBolus) = LastAction::ResumeSquareBolus
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := square_bolus_rate.itm.value]>> for assignment (Assignment, wp) in pb_square_delivered.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::pb_square_delivered.2
By: Assignment
P [465] << I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus and DURATIONS() >>
S [467] ->
Q [468] << CCB_RATE() and DURATIONS() and (realOf(I[[square_bolus_rate::itm::value,now]]) =
               PUMP_RATE()) >>
``` -/
theorem «pb_square_delivered.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pb_square_delivered_2_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[square_bolus_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in pb_square_delivered.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::pb_square_delivered.3
By: SendDataPort
P [468] << CCB_RATE() and DURATIONS() and RATE_OUT() >>
S [469] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «pb_square_delivered.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pb_square_delivered_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in pb_square_delivered.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::pb_square_delivered.3
By: SendDataPort
P [468] << CCB_RATE() and DURATIONS() and RATE_OUT() >>
S [469] ->
Q [243] << CCB_RATE() and DURATIONS() >>
``` -/
theorem «pb_square_delivered.3.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pb_square_delivered_3_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port hw_detected_failure (Accept) in alarm_halt_ButtonDuringSquare_hw_detected_failure.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.1
By: Accept
P [245] << (PB_RATE() and DURATIONS())
           and (hw_detected_failure@now and (exists v~Item that
                                               v in
                                            I[[hw_detected_failure::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(ButtonDuringSquare) ., now are
                  not
             (TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,u]]),u)
                      or (hw_detected_failure@u and (exists v~Item that
                            v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                or (stop_pumping_completely@u and (exists v~Item that
                                      v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                          or (pump_at_KVO_rate@u and (exists v~Item that
                                                v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                    >>
S [479] ->
Q [480] << PB_RATE() and DURATIONS() and hw_detected_failure@now >>
``` -/
theorem «alarm_halt_ButtonDuringSquare_hw_detected_failure.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_ButtonDuringSquare_hw_detected_failure_1_1 : begin_infusion,hw_detected_failure,stop_pumping_completely,pump_at_KVO_rate,patient_request_not_too_soon,at_max_drug_per_hour,ButtonDuringSquare~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (hw_detected_failure@now and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(ButtonDuringSquare) ., now are not
      (TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,u]]),u)
      or (hw_detected_failure@u and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]])))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and hw_detected_failure@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::SafetyStopPump]>> for assignment (Assignment, wp) in alarm_halt_ButtonDuringSquare_hw_detected_failure.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.2
By: Assignment
P [480] << PB_RATE() and DURATIONS() and hw_detected_failure@now >>
S [482] ->
Q [483] << (LastAction::SafetyStopPump) = LastAction::SafetyStopPump and DURATIONS() >>
``` -/
theorem «alarm_halt_ButtonDuringSquare_hw_detected_failure.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_ButtonDuringSquare_hw_detected_failure_2_1 : begin_infusion,hw_detected_failure,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and hw_detected_failure@now)
    implies
    ((LastAction::SafetyStopPump) = LastAction::SafetyStopPump
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate]>> for assignment (Assignment, wp) in alarm_halt_ButtonDuringSquare_hw_detected_failure.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.3
By: Assignment
P [483] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [485] ->
Q [486] << HALT() and DURATIONS() and (0.0 = PUMP_RATE()) >>
``` -/
theorem «alarm_halt_ButtonDuringSquare_hw_detected_failure.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_ButtonDuringSquare_hw_detected_failure_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (0.0 = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in alarm_halt_ButtonDuringSquare_hw_detected_failure.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.4
By: SendDataPort
P [486] << HALT() and DURATIONS() and RATE_OUT() >>
S [487] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «alarm_halt_ButtonDuringSquare_hw_detected_failure.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_ButtonDuringSquare_hw_detected_failure_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in alarm_halt_ButtonDuringSquare_hw_detected_failure.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.4
By: SendDataPort
P [486] << HALT() and DURATIONS() and RATE_OUT() >>
S [487] ->
Q [249] << HALT() >>
``` -/
theorem «alarm_halt_ButtonDuringSquare_hw_detected_failure.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_ButtonDuringSquare_hw_detected_failure_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port stop_pumping_completely (Accept) in alarm_halt_ButtonDuringSquare_stop_pumping_completely.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.1
By: Accept
P [245] << (PB_RATE() and DURATIONS())
           and (stop_pumping_completely@now and (exists v~Item that
                 v in I[[stop_pumping_completely::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(ButtonDuringSquare) ., now are
                  not
             (TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,u]]),u)
                      or (hw_detected_failure@u and (exists v~Item that
                            v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                or (stop_pumping_completely@u and (exists v~Item that
                                      v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                          or (pump_at_KVO_rate@u and (exists v~Item that
                                                v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                    >>
S [497] ->
Q [498] << PB_RATE() and DURATIONS() and stop_pumping_completely@now >>
``` -/
theorem «alarm_halt_ButtonDuringSquare_stop_pumping_completely.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_ButtonDuringSquare_stop_pumping_completely_1_1 : begin_infusion,hw_detected_failure,stop_pumping_completely,pump_at_KVO_rate,patient_request_not_too_soon,at_max_drug_per_hour,ButtonDuringSquare~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (stop_pumping_completely@now and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(ButtonDuringSquare) ., now are not
      (TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,u]]),u)
      or (hw_detected_failure@u and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]])))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and stop_pumping_completely@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::SafetyStopPump]>> for assignment (Assignment, wp) in alarm_halt_ButtonDuringSquare_stop_pumping_completely.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.2
By: Assignment
P [498] << PB_RATE() and DURATIONS() and stop_pumping_completely@now >>
S [500] ->
Q [501] << (LastAction::SafetyStopPump) = LastAction::SafetyStopPump and DURATIONS() >>
``` -/
theorem «alarm_halt_ButtonDuringSquare_stop_pumping_completely.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_ButtonDuringSquare_stop_pumping_completely_2_1 : begin_infusion,stop_pumping_completely,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and stop_pumping_completely@now)
    implies
    ((LastAction::SafetyStopPump) = LastAction::SafetyStopPump
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate]>> for assignment (Assignment, wp) in alarm_halt_ButtonDuringSquare_stop_pumping_completely.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.3
By: Assignment
P [501] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [503] ->
Q [504] << HALT() and DURATIONS() and (0.0 = PUMP_RATE()) >>
``` -/
theorem «alarm_halt_ButtonDuringSquare_stop_pumping_completely.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_ButtonDuringSquare_stop_pumping_completely_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (0.0 = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in alarm_halt_ButtonDuringSquare_stop_pumping_completely.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.4
By: SendDataPort
P [504] << HALT() and DURATIONS() and RATE_OUT() >>
S [505] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «alarm_halt_ButtonDuringSquare_stop_pumping_completely.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_ButtonDuringSquare_stop_pumping_completely_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in alarm_halt_ButtonDuringSquare_stop_pumping_completely.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.4
By: SendDataPort
P [504] << HALT() and DURATIONS() and RATE_OUT() >>
S [505] ->
Q [249] << HALT() >>
``` -/
theorem «alarm_halt_ButtonDuringSquare_stop_pumping_completely.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_ButtonDuringSquare_stop_pumping_completely_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port hw_detected_failure (Accept) in alarm_halt_PumpCCBRate_hw_detected_failure.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.1
By: Accept
P [243] << (CCB_RATE() and DURATIONS())
           and (hw_detected_failure@now and (exists v~Item that
                                               v in
                                            I[[hw_detected_failure::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpCCBRate) ., now are
                  not
           (TimedOut({cp_clinician_request_bolus},realOf(I[[Rate_Controller::square_duration,u]]),u)
                      or (patient_request_not_too_soon@u and (exists v~Item that
                            v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                                or (hw_detected_failure@u and (exists v~Item that
                                      v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                          or (stop_pumping_completely@u and (exists v~Item that
                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                    or (pump_at_KVO_rate@u and (exists v~Item that
                                                          v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                              >>
S [515] ->
Q [516] << CCB_RATE() and DURATIONS() and hw_detected_failure@now >>
``` -/
theorem «alarm_halt_PumpCCBRate_hw_detected_failure.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpCCBRate_hw_detected_failure_1_1 : begin_infusion,hw_detected_failure,stop_pumping_completely,pump_at_KVO_rate,patient_request_not_too_soon,cp_clinician_request_bolus,at_max_drug_per_hour,PumpCCBRate~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (hw_detected_failure@now and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(PumpCCBRate) ., now are not
      (TimedOut({cp_clinician_request_bolus},realOf(I[[Rate_Controller::square_duration,u]]),u)
      or (patient_request_not_too_soon@u and (exists v~Item that v in
      I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
      or (hw_detected_failure@u and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]])))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and hw_detected_failure@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::SafetyStopPump]>> for assignment (Assignment, wp) in alarm_halt_PumpCCBRate_hw_detected_failure.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.2
By: Assignment
P [516] << CCB_RATE() and DURATIONS() and hw_detected_failure@now >>
S [518] ->
Q [519] << (LastAction::SafetyStopPump) = LastAction::SafetyStopPump and DURATIONS() >>
``` -/
theorem «alarm_halt_PumpCCBRate_hw_detected_failure.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpCCBRate_hw_detected_failure_2_1 : begin_infusion,hw_detected_failure,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and hw_detected_failure@now)
    implies
    ((LastAction::SafetyStopPump) = LastAction::SafetyStopPump
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate]>> for assignment (Assignment, wp) in alarm_halt_PumpCCBRate_hw_detected_failure.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.3
By: Assignment
P [519] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [521] ->
Q [522] << HALT() and DURATIONS() and (0.0 = PUMP_RATE()) >>
``` -/
theorem «alarm_halt_PumpCCBRate_hw_detected_failure.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpCCBRate_hw_detected_failure_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (0.0 = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in alarm_halt_PumpCCBRate_hw_detected_failure.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.4
By: SendDataPort
P [522] << HALT() and DURATIONS() and RATE_OUT() >>
S [523] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «alarm_halt_PumpCCBRate_hw_detected_failure.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpCCBRate_hw_detected_failure_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in alarm_halt_PumpCCBRate_hw_detected_failure.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.4
By: SendDataPort
P [522] << HALT() and DURATIONS() and RATE_OUT() >>
S [523] ->
Q [249] << HALT() >>
``` -/
theorem «alarm_halt_PumpCCBRate_hw_detected_failure.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpCCBRate_hw_detected_failure_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port stop_pumping_completely (Accept) in alarm_halt_PumpCCBRate_stop_pumping_completely.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.1
By: Accept
P [243] << (CCB_RATE() and DURATIONS())
           and (stop_pumping_completely@now and (exists v~Item that
                 v in I[[stop_pumping_completely::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpCCBRate) ., now are
                  not
           (TimedOut({cp_clinician_request_bolus},realOf(I[[Rate_Controller::square_duration,u]]),u)
                      or (patient_request_not_too_soon@u and (exists v~Item that
                            v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                                or (hw_detected_failure@u and (exists v~Item that
                                      v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                          or (stop_pumping_completely@u and (exists v~Item that
                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                    or (pump_at_KVO_rate@u and (exists v~Item that
                                                          v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                              >>
S [533] ->
Q [534] << CCB_RATE() and DURATIONS() and stop_pumping_completely@now >>
``` -/
theorem «alarm_halt_PumpCCBRate_stop_pumping_completely.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpCCBRate_stop_pumping_completely_1_1 : begin_infusion,hw_detected_failure,stop_pumping_completely,pump_at_KVO_rate,patient_request_not_too_soon,cp_clinician_request_bolus,at_max_drug_per_hour,PumpCCBRate~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (stop_pumping_completely@now and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(PumpCCBRate) ., now are not
      (TimedOut({cp_clinician_request_bolus},realOf(I[[Rate_Controller::square_duration,u]]),u)
      or (patient_request_not_too_soon@u and (exists v~Item that v in
      I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
      or (hw_detected_failure@u and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]])))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and stop_pumping_completely@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::SafetyStopPump]>> for assignment (Assignment, wp) in alarm_halt_PumpCCBRate_stop_pumping_completely.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.2
By: Assignment
P [534] << CCB_RATE() and DURATIONS() and stop_pumping_completely@now >>
S [536] ->
Q [537] << (LastAction::SafetyStopPump) = LastAction::SafetyStopPump and DURATIONS() >>
``` -/
theorem «alarm_halt_PumpCCBRate_stop_pumping_completely.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpCCBRate_stop_pumping_completely_2_1 : begin_infusion,stop_pumping_completely,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and stop_pumping_completely@now)
    implies
    ((LastAction::SafetyStopPump) = LastAction::SafetyStopPump
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate]>> for assignment (Assignment, wp) in alarm_halt_PumpCCBRate_stop_pumping_completely.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.3
By: Assignment
P [537] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [539] ->
Q [540] << HALT() and DURATIONS() and (0.0 = PUMP_RATE()) >>
``` -/
theorem «alarm_halt_PumpCCBRate_stop_pumping_completely.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpCCBRate_stop_pumping_completely_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (0.0 = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in alarm_halt_PumpCCBRate_stop_pumping_completely.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.4
By: SendDataPort
P [540] << HALT() and DURATIONS() and RATE_OUT() >>
S [541] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «alarm_halt_PumpCCBRate_stop_pumping_completely.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpCCBRate_stop_pumping_completely_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in alarm_halt_PumpCCBRate_stop_pumping_completely.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.4
By: SendDataPort
P [540] << HALT() and DURATIONS() and RATE_OUT() >>
S [541] ->
Q [249] << HALT() >>
``` -/
theorem «alarm_halt_PumpCCBRate_stop_pumping_completely.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpCCBRate_stop_pumping_completely_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port hw_detected_failure (Accept) in alarm_halt_PumpBasalRate_hw_detected_failure.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.1
By: Accept
P [239] << (BASAL_RATE_A() and DURATIONS())
           and (hw_detected_failure@now and (exists v~Item that
                                               v in
                                            I[[hw_detected_failure::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpBasalRate) ., now are
                  not ((patient_request_not_too_soon@u and (exists v~Item that
                        v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                            or (cp_clinician_request_bolus@u and (exists v~Item that
                                  v in I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))
                                      or (hw_detected_failure@u and (exists v~Item that
                                            v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                or
                                                (stop_pumping_completely@u and (exists v~Item that
                                                      v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                          or
                                                          (pump_at_KVO_rate@u
                                                          and (exists v~Item that
                                                                v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                                    >>
S [551] ->
Q [552] << BASAL_RATE_A() and DURATIONS() and hw_detected_failure@now >>
``` -/
theorem «alarm_halt_PumpBasalRate_hw_detected_failure.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpBasalRate_hw_detected_failure_1_1 : begin_infusion,hw_detected_failure,stop_pumping_completely,pump_at_KVO_rate,patient_request_not_too_soon,cp_clinician_request_bolus,at_max_drug_per_hour,PumpBasalRate~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (hw_detected_failure@now and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(PumpBasalRate) ., now are not
      ((patient_request_not_too_soon@u and (exists v~Item that v in
      I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
      or (cp_clinician_request_bolus@u and (exists v~Item that v in
      I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))
      or (hw_detected_failure@u and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]])))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and hw_detected_failure@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::SafetyStopPump]>> for assignment (Assignment, wp) in alarm_halt_PumpBasalRate_hw_detected_failure.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.2
By: Assignment
P [552] << BASAL_RATE_A() and DURATIONS() and hw_detected_failure@now >>
S [554] ->
Q [555] << (LastAction::SafetyStopPump) = LastAction::SafetyStopPump and DURATIONS() >>
``` -/
theorem «alarm_halt_PumpBasalRate_hw_detected_failure.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpBasalRate_hw_detected_failure_2_1 : begin_infusion,hw_detected_failure,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and hw_detected_failure@now)
    implies
    ((LastAction::SafetyStopPump) = LastAction::SafetyStopPump
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate]>> for assignment (Assignment, wp) in alarm_halt_PumpBasalRate_hw_detected_failure.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.3
By: Assignment
P [555] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [557] ->
Q [558] << HALT() and DURATIONS() and (0.0 = PUMP_RATE()) >>
``` -/
theorem «alarm_halt_PumpBasalRate_hw_detected_failure.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpBasalRate_hw_detected_failure_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (0.0 = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in alarm_halt_PumpBasalRate_hw_detected_failure.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.4
By: SendDataPort
P [558] << HALT() and DURATIONS() and RATE_OUT() >>
S [559] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «alarm_halt_PumpBasalRate_hw_detected_failure.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpBasalRate_hw_detected_failure_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in alarm_halt_PumpBasalRate_hw_detected_failure.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.4
By: SendDataPort
P [558] << HALT() and DURATIONS() and RATE_OUT() >>
S [559] ->
Q [249] << HALT() >>
``` -/
theorem «alarm_halt_PumpBasalRate_hw_detected_failure.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpBasalRate_hw_detected_failure_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port stop_pumping_completely (Accept) in alarm_halt_PumpBasalRate_stop_pumping_completely.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.1
By: Accept
P [239] << (BASAL_RATE_A() and DURATIONS())
           and (stop_pumping_completely@now and (exists v~Item that
                 v in I[[stop_pumping_completely::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpBasalRate) ., now are
                  not ((patient_request_not_too_soon@u and (exists v~Item that
                        v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                            or (cp_clinician_request_bolus@u and (exists v~Item that
                                  v in I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))
                                      or (hw_detected_failure@u and (exists v~Item that
                                            v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                or
                                                (stop_pumping_completely@u and (exists v~Item that
                                                      v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                          or
                                                          (pump_at_KVO_rate@u
                                                          and (exists v~Item that
                                                                v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                                    >>
S [569] ->
Q [570] << BASAL_RATE_A() and DURATIONS() and stop_pumping_completely@now >>
``` -/
theorem «alarm_halt_PumpBasalRate_stop_pumping_completely.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpBasalRate_stop_pumping_completely_1_1 : begin_infusion,hw_detected_failure,stop_pumping_completely,pump_at_KVO_rate,patient_request_not_too_soon,cp_clinician_request_bolus,at_max_drug_per_hour,PumpBasalRate~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (stop_pumping_completely@now and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(PumpBasalRate) ., now are not
      ((patient_request_not_too_soon@u and (exists v~Item that v in
      I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
      or (cp_clinician_request_bolus@u and (exists v~Item that v in
      I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))
      or (hw_detected_failure@u and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]])))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and stop_pumping_completely@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::SafetyStopPump]>> for assignment (Assignment, wp) in alarm_halt_PumpBasalRate_stop_pumping_completely.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.2
By: Assignment
P [570] << BASAL_RATE_A() and DURATIONS() and stop_pumping_completely@now >>
S [572] ->
Q [573] << (LastAction::SafetyStopPump) = LastAction::SafetyStopPump and DURATIONS() >>
``` -/
theorem «alarm_halt_PumpBasalRate_stop_pumping_completely.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpBasalRate_stop_pumping_completely_2_1 : begin_infusion,stop_pumping_completely,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and stop_pumping_completely@now)
    implies
    ((LastAction::SafetyStopPump) = LastAction::SafetyStopPump
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate]>> for assignment (Assignment, wp) in alarm_halt_PumpBasalRate_stop_pumping_completely.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.3
By: Assignment
P [573] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [575] ->
Q [576] << HALT() and DURATIONS() and (0.0 = PUMP_RATE()) >>
``` -/
theorem «alarm_halt_PumpBasalRate_stop_pumping_completely.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpBasalRate_stop_pumping_completely_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (0.0 = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in alarm_halt_PumpBasalRate_stop_pumping_completely.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.4
By: SendDataPort
P [576] << HALT() and DURATIONS() and RATE_OUT() >>
S [577] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «alarm_halt_PumpBasalRate_stop_pumping_completely.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpBasalRate_stop_pumping_completely_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in alarm_halt_PumpBasalRate_stop_pumping_completely.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.4
By: SendDataPort
P [576] << HALT() and DURATIONS() and RATE_OUT() >>
S [577] ->
Q [249] << HALT() >>
``` -/
theorem «alarm_halt_PumpBasalRate_stop_pumping_completely.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpBasalRate_stop_pumping_completely_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port hw_detected_failure (Accept) in alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.1
By: Accept
P [241] << (PB_RATE() and DURATIONS())
           and (hw_detected_failure@now and (exists v~Item that
                                               v in
                                            I[[hw_detected_failure::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpPatientButtonVTBI) ., now are
                  not
             (TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,u]]),u)
                      or (hw_detected_failure@u and (exists v~Item that
                            v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                or (stop_pumping_completely@u and (exists v~Item that
                                      v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                          or (pump_at_KVO_rate@u and (exists v~Item that
                                                v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                    >>
S [587] ->
Q [588] << PB_RATE() and DURATIONS() and hw_detected_failure@now >>
``` -/
theorem «alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpPatientButtonVTBI_hw_detected_failure_1_1 : begin_infusion,hw_detected_failure,stop_pumping_completely,pump_at_KVO_rate,patient_request_not_too_soon,at_max_drug_per_hour,PumpPatientButtonVTBI~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (hw_detected_failure@now and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(PumpPatientButtonVTBI) ., now are not
      (TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,u]]),u)
      or (hw_detected_failure@u and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]])))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and hw_detected_failure@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::SafetyStopPump]>> for assignment (Assignment, wp) in alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.2
By: Assignment
P [588] << PB_RATE() and DURATIONS() and hw_detected_failure@now >>
S [590] ->
Q [591] << (LastAction::SafetyStopPump) = LastAction::SafetyStopPump and DURATIONS() >>
``` -/
theorem «alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpPatientButtonVTBI_hw_detected_failure_2_1 : begin_infusion,hw_detected_failure,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and hw_detected_failure@now)
    implies
    ((LastAction::SafetyStopPump) = LastAction::SafetyStopPump
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate]>> for assignment (Assignment, wp) in alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.3
By: Assignment
P [591] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [593] ->
Q [594] << HALT() and DURATIONS() and (0.0 = PUMP_RATE()) >>
``` -/
theorem «alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpPatientButtonVTBI_hw_detected_failure_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (0.0 = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4
By: SendDataPort
P [594] << HALT() and DURATIONS() and RATE_OUT() >>
S [595] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpPatientButtonVTBI_hw_detected_failure_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4
By: SendDataPort
P [594] << HALT() and DURATIONS() and RATE_OUT() >>
S [595] ->
Q [249] << HALT() >>
``` -/
theorem «alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpPatientButtonVTBI_hw_detected_failure_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port stop_pumping_completely (Accept) in alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.1
By: Accept
P [241] << (PB_RATE() and DURATIONS())
           and (stop_pumping_completely@now and (exists v~Item that
                 v in I[[stop_pumping_completely::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpPatientButtonVTBI) ., now are
                  not
             (TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,u]]),u)
                      or (hw_detected_failure@u and (exists v~Item that
                            v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                or (stop_pumping_completely@u and (exists v~Item that
                                      v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                          or (pump_at_KVO_rate@u and (exists v~Item that
                                                v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                    >>
S [605] ->
Q [606] << PB_RATE() and DURATIONS() and stop_pumping_completely@now >>
``` -/
theorem «alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely_1_1 : begin_infusion,hw_detected_failure,stop_pumping_completely,pump_at_KVO_rate,patient_request_not_too_soon,at_max_drug_per_hour,PumpPatientButtonVTBI~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (stop_pumping_completely@now and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(PumpPatientButtonVTBI) ., now are not
      (TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,u]]),u)
      or (hw_detected_failure@u and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]])))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and stop_pumping_completely@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::SafetyStopPump]>> for assignment (Assignment, wp) in alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.2
By: Assignment
P [606] << PB_RATE() and DURATIONS() and stop_pumping_completely@now >>
S [608] ->
Q [609] << (LastAction::SafetyStopPump) = LastAction::SafetyStopPump and DURATIONS() >>
``` -/
theorem «alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely_2_1 : begin_infusion,stop_pumping_completely,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and stop_pumping_completely@now)
    implies
    ((LastAction::SafetyStopPump) = LastAction::SafetyStopPump
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate]>> for assignment (Assignment, wp) in alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.3
By: Assignment
P [609] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [611] ->
Q [612] << HALT() and DURATIONS() and (0.0 = PUMP_RATE()) >>
``` -/
theorem «alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (0.0 = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4
By: SendDataPort
P [612] << HALT() and DURATIONS() and RATE_OUT() >>
S [613] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4
By: SendDataPort
P [612] << HALT() and DURATIONS() and RATE_OUT() >>
S [613] ->
Q [249] << HALT() >>
``` -/
theorem «alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port pump_at_KVO_rate (Accept) in alarm_kvo_ButtonDuringSquare.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_ButtonDuringSquare.1
By: Accept
P [245] << (PB_RATE() and DURATIONS())
           and (pump_at_KVO_rate@now and (exists v~Item that
                                            v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(ButtonDuringSquare) ., now are
                  not
             (TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,u]]),u)
                      or (hw_detected_failure@u and (exists v~Item that
                            v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                or (stop_pumping_completely@u and (exists v~Item that
                                      v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                          or (pump_at_KVO_rate@u and (exists v~Item that
                                                v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                    >>
S [623] ->
Q [624] << PB_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
``` -/
theorem «alarm_kvo_ButtonDuringSquare.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_ButtonDuringSquare_1_1 : begin_infusion,hw_detected_failure,stop_pumping_completely,pump_at_KVO_rate,patient_request_not_too_soon,at_max_drug_per_hour,ButtonDuringSquare~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (pump_at_KVO_rate@now and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(ButtonDuringSquare) ., now are not
      (TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,u]]),u)
      or (hw_detected_failure@u and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]])))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and pump_at_KVO_rate@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::KVOalarm]>> for assignment (Assignment, wp) in alarm_kvo_ButtonDuringSquare.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_ButtonDuringSquare.2
By: Assignment
P [624] << PB_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
S [626] ->
Q [627] << (LastAction::KVOalarm) = LastAction::KVOalarm and DURATIONS() >>
``` -/
theorem «alarm_kvo_ButtonDuringSquare.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_ButtonDuringSquare_2_1 : begin_infusion,pump_at_KVO_rate,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and pump_at_KVO_rate@now)
    implies
    ((LastAction::KVOalarm) = LastAction::KVOalarm and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate as iPCA_Types::FlowRate]>> for assignment (Assignment, wp) in alarm_kvo_ButtonDuringSquare.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_ButtonDuringSquare.3
By: Assignment
P [627] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
S [629] ->
Q [630] << KVO_RATE() and DURATIONS() and (1.0 = PUMP_RATE()) >>
``` -/
theorem «alarm_kvo_ButtonDuringSquare.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_ButtonDuringSquare_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::KVOalarm and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::KVOcommand or I[[Rate_Controller::la,now]] = LastAction::KVOalarm
      or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (1.0 = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in alarm_kvo_ButtonDuringSquare.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_ButtonDuringSquare.4
By: SendDataPort
P [630] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [631] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «alarm_kvo_ButtonDuringSquare.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_ButtonDuringSquare_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::KVOcommand or I[[Rate_Controller::la,now]] = LastAction::KVOalarm
      or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in alarm_kvo_ButtonDuringSquare.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_ButtonDuringSquare.4
By: SendDataPort
P [630] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [631] ->
Q [247] << KVO_RATE() and DURATIONS() >>
``` -/
theorem «alarm_kvo_ButtonDuringSquare.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_ButtonDuringSquare_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::KVOcommand or I[[Rate_Controller::la,now]] = LastAction::KVOalarm
      or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::KVOcommand or I[[Rate_Controller::la,now]] = LastAction::KVOalarm
      or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port pump_at_KVO_rate (Accept) in alarm_kvo_PumpCCBRate.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_PumpCCBRate.1
By: Accept
P [243] << (CCB_RATE() and DURATIONS())
           and (pump_at_KVO_rate@now and (exists v~Item that
                                            v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpCCBRate) ., now are
                  not
           (TimedOut({cp_clinician_request_bolus},realOf(I[[Rate_Controller::square_duration,u]]),u)
                      or (patient_request_not_too_soon@u and (exists v~Item that
                            v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                                or (hw_detected_failure@u and (exists v~Item that
                                      v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                          or (stop_pumping_completely@u and (exists v~Item that
                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                    or (pump_at_KVO_rate@u and (exists v~Item that
                                                          v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                              >>
S [641] ->
Q [642] << CCB_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
``` -/
theorem «alarm_kvo_PumpCCBRate.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_PumpCCBRate_1_1 : begin_infusion,hw_detected_failure,stop_pumping_completely,pump_at_KVO_rate,patient_request_not_too_soon,cp_clinician_request_bolus,at_max_drug_per_hour,PumpCCBRate~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (pump_at_KVO_rate@now and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(PumpCCBRate) ., now are not
      (TimedOut({cp_clinician_request_bolus},realOf(I[[Rate_Controller::square_duration,u]]),u)
      or (patient_request_not_too_soon@u and (exists v~Item that v in
      I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
      or (hw_detected_failure@u and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]])))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and pump_at_KVO_rate@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::KVOalarm]>> for assignment (Assignment, wp) in alarm_kvo_PumpCCBRate.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_PumpCCBRate.2
By: Assignment
P [642] << CCB_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
S [644] ->
Q [645] << (LastAction::KVOalarm) = LastAction::KVOalarm and DURATIONS() >>
``` -/
theorem «alarm_kvo_PumpCCBRate.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_PumpCCBRate_2_1 : begin_infusion,pump_at_KVO_rate,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and pump_at_KVO_rate@now)
    implies
    ((LastAction::KVOalarm) = LastAction::KVOalarm and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate as iPCA_Types::FlowRate]>> for assignment (Assignment, wp) in alarm_kvo_PumpCCBRate.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_PumpCCBRate.3
By: Assignment
P [645] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
S [647] ->
Q [648] << KVO_RATE() and DURATIONS() and (1.0 = PUMP_RATE()) >>
``` -/
theorem «alarm_kvo_PumpCCBRate.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_PumpCCBRate_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::KVOalarm and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::KVOcommand or I[[Rate_Controller::la,now]] = LastAction::KVOalarm
      or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (1.0 = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in alarm_kvo_PumpCCBRate.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_PumpCCBRate.4
By: SendDataPort
P [648] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [649] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «alarm_kvo_PumpCCBRate.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_PumpCCBRate_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::KVOcommand or I[[Rate_Controller::la,now]] = LastAction::KVOalarm
      or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in alarm_kvo_PumpCCBRate.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_PumpCCBRate.4
By: SendDataPort
P [648] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [649] ->
Q [247] << KVO_RATE() and DURATIONS() >>
``` -/
theorem «alarm_kvo_PumpCCBRate.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_PumpCCBRate_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::KVOcommand or I[[Rate_Controller::la,now]] = LastAction::KVOalarm
      or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::KVOcommand or I[[Rate_Controller::la,now]] = LastAction::KVOalarm
      or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port pump_at_KVO_rate (Accept) in alarm_kvo_PumpBasalRate.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_PumpBasalRate.1
By: Accept
P [239] << (BASAL_RATE_A() and DURATIONS())
           and (pump_at_KVO_rate@now and (exists v~Item that
                                            v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpBasalRate) ., now are
                  not ((patient_request_not_too_soon@u and (exists v~Item that
                        v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                            or (cp_clinician_request_bolus@u and (exists v~Item that
                                  v in I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))
                                      or (hw_detected_failure@u and (exists v~Item that
                                            v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                or
                                                (stop_pumping_completely@u and (exists v~Item that
                                                      v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                          or
                                                          (pump_at_KVO_rate@u
                                                          and (exists v~Item that
                                                                v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                                    >>
S [659] ->
Q [660] << BASAL_RATE_A() and DURATIONS() and pump_at_KVO_rate@now >>
``` -/
theorem «alarm_kvo_PumpBasalRate.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_PumpBasalRate_1_1 : begin_infusion,hw_detected_failure,stop_pumping_completely,pump_at_KVO_rate,patient_request_not_too_soon,cp_clinician_request_bolus,at_max_drug_per_hour,PumpBasalRate~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (pump_at_KVO_rate@now and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(PumpBasalRate) ., now are not
      ((patient_request_not_too_soon@u and (exists v~Item that v in
      I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
      or (cp_clinician_request_bolus@u and (exists v~Item that v in
      I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))
      or (hw_detected_failure@u and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]])))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and pump_at_KVO_rate@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::KVOalarm]>> for assignment (Assignment, wp) in alarm_kvo_PumpBasalRate.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_PumpBasalRate.2
By: Assignment
P [660] << BASAL_RATE_A() and DURATIONS() and pump_at_KVO_rate@now >>
S [662] ->
Q [663] << (LastAction::KVOalarm) = LastAction::KVOalarm and DURATIONS() >>
``` -/
theorem «alarm_kvo_PumpBasalRate.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_PumpBasalRate_2_1 : begin_infusion,pump_at_KVO_rate,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and pump_at_KVO_rate@now)
    implies
    ((LastAction::KVOalarm) = LastAction::KVOalarm and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate as iPCA_Types::FlowRate]>> for assignment (Assignment, wp) in alarm_kvo_PumpBasalRate.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_PumpBasalRate.3
By: Assignment
P [663] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
S [665] ->
Q [666] << KVO_RATE() and DURATIONS() and (1.0 = PUMP_RATE()) >>
``` -/
theorem «alarm_kvo_PumpBasalRate.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_PumpBasalRate_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::KVOalarm and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::KVOcommand or I[[Rate_Controller::la,now]] = LastAction::KVOalarm
      or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (1.0 = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in alarm_kvo_PumpBasalRate.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_PumpBasalRate.4
By: SendDataPort
P [666] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [667] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «alarm_kvo_PumpBasalRate.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_PumpBasalRate_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::KVOcommand or I[[Rate_Controller::la,now]] = LastAction::KVOalarm
      or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in alarm_kvo_PumpBasalRate.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_PumpBasalRate.4
By: SendDataPort
P [666] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [667] ->
Q [247] << KVO_RATE() and DURATIONS() >>
``` -/
theorem «alarm_kvo_PumpBasalRate.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_PumpBasalRate_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::KVOcommand or I[[Rate_Controller::la,now]] = LastAction::KVOalarm
      or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::KVOcommand or I[[Rate_Controller::la,now]] = LastAction::KVOalarm
      or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  po_tauto

/-- Rate_Controller.i: <<P>> -> <<Q>> for input on port pump_at_KVO_rate (Accept) in alarm_kvo_PumpPatientButtonVTBI.1

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.1
By: Accept
P [241] << (PB_RATE() and DURATIONS())
           and (pump_at_KVO_rate@now and (exists v~Item that
                                            v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpPatientButtonVTBI) ., now are
                  not
             (TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,u]]),u)
                      or (hw_detected_failure@u and (exists v~Item that
                            v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                or (stop_pumping_completely@u and (exists v~Item that
                                      v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                          or (pump_at_KVO_rate@u and (exists v~Item that
                                                v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                    >>
S [677] ->
Q [678] << PB_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
``` -/
theorem «alarm_kvo_PumpPatientButtonVTBI.1.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_PumpPatientButtonVTBI_1_1 : begin_infusion,hw_detected_failure,stop_pumping_completely,pump_at_KVO_rate,patient_request_not_too_soon,at_max_drug_per_hour,PumpPatientButtonVTBI~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))) and
      (pump_at_KVO_rate@now and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(PumpPatientButtonVTBI) ., now are not
      (TimedOut({patient_request_not_too_soon},realOf(I[[Rate_Controller::pb_duration,u]]),u)
      or (hw_detected_failure@u and (exists v~Item that v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
      or (stop_pumping_completely@u and (exists v~Item that v in
      I[[stop_pumping_completely::incomingBuffer::elements,u]]))
      or (pump_at_KVO_rate@u and (exists v~Item that v in I[[pump_at_KVO_rate::incomingBuffer::elements,u]])))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and pump_at_KVO_rate@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[la := iPCA_Types::LastAction::KVOalarm]>> for assignment (Assignment, wp) in alarm_kvo_PumpPatientButtonVTBI.2

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.2
By: Assignment
P [678] << PB_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
S [680] ->
Q [681] << (LastAction::KVOalarm) = LastAction::KVOalarm and DURATIONS() >>
``` -/
theorem «alarm_kvo_PumpPatientButtonVTBI.2.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_PumpPatientButtonVTBI_2_1 : begin_infusion,pump_at_KVO_rate,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and pump_at_KVO_rate@now)
    implies
    ((LastAction::KVOalarm) = LastAction::KVOalarm and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-- Rate_Controller.i: <<P>> -> <<Q[infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate as iPCA_Types::FlowRate]>> for assignment (Assignment, wp) in alarm_kvo_PumpPatientButtonVTBI.3

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.3
By: Assignment
P [681] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
S [683] ->
Q [684] << KVO_RATE() and DURATIONS() and (1.0 = PUMP_RATE()) >>
``` -/
theorem «alarm_kvo_PumpPatientButtonVTBI.3.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_PumpPatientButtonVTBI_3_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::KVOalarm and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 *
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]])
      / realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::KVOcommand or I[[Rate_Controller::la,now]] = LastAction::KVOalarm
      or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (1.0 = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- la is the literal the transition set (its precondition):  PUMP_RATE()'s if chain selects
  -- the assigned value's case, which the assumptions (the properties' and in ports' values) give
  simp only [PO.dsl_and, PO.dsl_or, PO.dsl_eq] at hP ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | ((try casesm* _ ∨ _) <;>
       (simp only [*, PO.enumItem_eq_iff, String.reduceEq, ↓reduceIte, or_false, false_or, or_self]
        all_goals
          simp only [PO.dsl_and, PO.dsl_eq] at hA
          casesm* _ ∧ _
          first | linarith | (simp only [*]) | norm_num [*]))

/-- Rate_Controller.i: <<P>> -> <<V(infusion_flow_rate)>> for output on data port infusion_flow_rate (SendDataPort) in alarm_kvo_PumpPatientButtonVTBI.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.4
By: SendDataPort
P [684] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [685] ->
Q [140] << realOf(I[[infusion_flow_rate::itm::value,now]]) = PUMP_RATE() >>
``` -/
theorem «alarm_kvo_PumpPatientButtonVTBI.4.1» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_PumpPatientButtonVTBI_4_1 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::KVOcommand or I[[Rate_Controller::la,now]] = LastAction::KVOalarm
      or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]])))) >>) := by
  po_last

/-- Rate_Controller.i: <<P>> -> <<Q>> for output on data port infusion_flow_rate (SendDataPort) in alarm_kvo_PumpPatientButtonVTBI.4

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.4
By: SendDataPort
P [684] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [685] ->
Q [247] << KVO_RATE() and DURATIONS() >>
``` -/
theorem «alarm_kvo_PumpPatientButtonVTBI.4.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << alarm_kvo_PumpPatientButtonVTBI_4_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - 60 * realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i)) / 3600) >=
      realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]])))) and
      (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[square_bolus_rate::itm::value,now]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[basal_rate::itm::value,now]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[vtbi::itm::value,now]])
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] =
      I[[Rate_Controller::PATIENT_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::SQUARE_BOLUS_RATE,now]] = I[[Rate_Controller::SQUARE_BOLUS_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::BASAL_RATE,now]] = I[[Rate_Controller::BASAL_RATE,instant(seconds(now))]])
      and (I[[Rate_Controller::PRESCRIBED_VTBI,now]] = I[[Rate_Controller::PRESCRIBED_VTBI,instant(seconds(now))]])
      and (realOf(I[[square_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::SQUARE_BOLUS_RATE,now]]))
      and (realOf(I[[patient_bolus_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[basal_rate::itm::value,now]]) = realOf(I[[iPCA_Assertions::BASAL_RATE,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = 600.0) and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = 1.0))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::KVOcommand or I[[Rate_Controller::la,now]] = LastAction::KVOalarm
      or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))) and
      (realOf(I[[infusion_flow_rate::itm::value,now]]) = (if (I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming)
      then 0 else if (I[[Rate_Controller::la,now]] = LastAction::KVOcommand
      or I[[Rate_Controller::la,now]] = LastAction::KVOalarm or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      then realOf(I[[iPCA_Properties::KVO_Rate,now]]) else if (I[[Rate_Controller::la,now]] = LastAction::PatientButton)
      then realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])
      else if (I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus
      or I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus)
      then realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) else if
      (I[[Rate_Controller::la,now]] = LastAction::StartPriming) then realOf(I[[iPCA_Properties::Prime_Rate,now]])
      else realOf(I[[Rate_Controller::BASAL_RATE,now]]))))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::KVOcommand or I[[Rate_Controller::la,now]] = LastAction::KVOalarm
      or I[[Rate_Controller::la,now]] = LastAction::TooMuchJuice)
      and ((realOf(I[[Rate_Controller::pb_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and
      (realOf(I[[Rate_Controller::square_duration,now]]) = 3600 * realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  po_tauto

end PCA_2.Rate_Controller.i
