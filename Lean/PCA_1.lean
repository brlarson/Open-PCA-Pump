import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# PCA_1:  PCA_0.po with successions reduced

Generated from `PCA_1.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace PCA_1.Rate_Controller.i

/-- Rate_Controller.i: Serban's Theorem:  disjunction of execute conditions leaving state CheckPBR, <<M(CheckPBR)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [521] << RxOKAY() >>
S [520] ->
Q [569] << ((realOf(I[[patient_bolus_rate::itm::value,now]]) <= 0)
               or (realOf(I[[square_bolus_rate::itm::value,now]]) <= 0))
           or ((realOf(I[[patient_bolus_rate::itm::value,now]]) > 0)
               and (realOf(I[[square_bolus_rate::itm::value,now]]) > 0)) >>
``` -/
theorem CheckPBR_serban (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << CheckPBR_serban : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (realOf(I[[Rate_Controller::square_duration,now]]) =
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]])) and
      (begin_infusion@now implies ((I[[iPCA_Assertions::RxOKAY,now]] = true)))
      and (patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
      and (at_max_drug_per_hour@now implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      that (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >=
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
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Max_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]) = 21600)
      and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = (1 / 3600000000)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true))
    implies
    (((realOf(I[[patient_bolus_rate::itm::value,now]]) <= 0) or (realOf(I[[square_bolus_rate::itm::value,now]]) <= 0))
      or ((realOf(I[[patient_bolus_rate::itm::value,now]]) > 0)
      and (realOf(I[[square_bolus_rate::itm::value,now]]) > 0)))) >>) := by
  simp only [holds, id]; intros
  -- patient_bolus_rate and square_bolus_rate are reals:  either one is not positive, or both are
  have key : ∀ a b : ℝ, (a ≤ (0 : ℕ) ∨ b ≤ (0 : ℕ)) ∨ ((0 : ℕ) < a ∧ (0 : ℕ) < b) := by
    intro a b
    rcases le_or_gt a (0 : ℕ) with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_or_gt b (0 : ℕ) with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr ⟨h, h'⟩
  exact key _ _

/-- Rate_Controller.i: Serban's Theorem:  disjunction of execute conditions leaving state CheckDuration, <<M(CheckDuration)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [533] << BASAL_RATE_A() and PB_DURATION_A() >>
S [532] ->
Q [762] << (((realOf(I[[Rate_Controller::square_duration,now]]) <= 0.0)
               or (realOf(I[[Rate_Controller::square_duration,now]]) <
               realOf(I[[minimum_time_between_bolus::itm::value,now]])))
               or (realOf(I[[Rate_Controller::square_duration,now]]) > 21600))
           or (((realOf(I[[Rate_Controller::square_duration,now]]) > 0.0)
               and (realOf(I[[Rate_Controller::square_duration,now]]) >=
               realOf(I[[minimum_time_between_bolus::itm::value,now]])))
               and (realOf(I[[Rate_Controller::square_duration,now]]) <= 21600)) >>
``` -/
theorem CheckDuration_serban (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << CheckDuration_serban : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (realOf(I[[Rate_Controller::square_duration,now]]) =
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]])) and
      (begin_infusion@now implies ((I[[iPCA_Assertions::RxOKAY,now]] = true)))
      and (patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
      and (at_max_drug_per_hour@now implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      that (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >=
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
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Max_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]) = 21600)
      and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = (1 / 3600000000)))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and (realOf(I[[Rate_Controller::pb_duration,now]]) = realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])))
    implies
    ((((realOf(I[[Rate_Controller::square_duration,now]]) <= 0.0)
      or (realOf(I[[Rate_Controller::square_duration,now]]) < realOf(I[[minimum_time_between_bolus::itm::value,now]])))
      or (realOf(I[[Rate_Controller::square_duration,now]]) > 21600))
      or (((realOf(I[[Rate_Controller::square_duration,now]]) > 0.0)
      and (realOf(I[[Rate_Controller::square_duration,now]]) >=
      realOf(I[[minimum_time_between_bolus::itm::value,now]])))
      and (realOf(I[[Rate_Controller::square_duration,now]]) <= 21600)))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the duration is a real:  within the limits, or not
  have key : ∀ z d l u : ℝ, ((d ≤ z ∨ d < l) ∨ u < d) ∨ ((z < d ∧ l ≤ d) ∧ d ≤ u) := by
    intro z d l u
    rcases le_or_gt d z with h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · rcases lt_or_ge d l with h1 | h1
      · exact Or.inl (Or.inl (Or.inr h1))
      · rcases lt_or_ge u d with h2 | h2
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨⟨h, h1⟩, h2⟩
  exact key _ _ _ _

/-! ### Rate_Controller.i::rxo.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for rxo

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::rxo
By: reduce succession
P [558] << (begin_infusion@now and (exists v~Item that
                                      v in I[[begin_infusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(WaitForRx) ., now are
                  not (begin_infusion@u and (exists v~Item that
                                               v in
                                                  I[[begin_infusion::incomingBuffer::elements,u]])))
                                                   >>
S [563] accept AadlEvent via begin_infusion
Q [564] << begin_infusion@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::rxo.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Rate_Controller.i: <<Q1>> -> <<Q>> in sequential composition for rxo

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::rxo
By: reduce succession
P [564] << begin_infusion@now >>
S [565] ->
Q [521] << RxOKAY() >>
``` -/
theorem «rxo.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << rxo_2 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (realOf(I[[Rate_Controller::square_duration,now]]) =
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]])) and
      (begin_infusion@now implies ((I[[iPCA_Assertions::RxOKAY,now]] = true)))
      and (patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
      and (at_max_drug_per_hour@now implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      that (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >=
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
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Max_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]) = 21600)
      and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = (1 / 3600000000)))
    implies
    ((begin_infusion@now)
    implies
    ((I[[iPCA_Assertions::RxOKAY,now]] = true))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-! ### Rate_Controller.i::pbrok.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for pbrok

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pbrok
By: reduce succession
P [521] << RxOKAY()
           and ((realOf(I[[patient_bolus_rate::itm::value,now]]) > 0)
               and (realOf(I[[square_bolus_rate::itm::value,now]]) > 0)) >>
S [581] assign pb_duration := vtbi.itm.value / patient_bolus_rate.itm.value
Q [582] << RxOKAY() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pbrok.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pbrok.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for pbrok

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pbrok
By: reduce succession
P [582] << RxOKAY() and PB_DURATION_A() >>
S [583] assign square_duration := vtbi.itm.value / square_bolus_rate.itm.value
Q [584] << RxOKAY() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pbrok.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::rxpri.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for rxpri

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::rxpri
By: reduce succession
P [523] << (RxOKAY() and PB_DURATION_A())
           and (begin_priming@now and (exists v~Item that
                                         v in I[[begin_priming::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(RxApproved) ., now are
                  not (begin_priming@u and (exists v~Item that
                                              v in I[[begin_priming::incomingBuffer::elements,u]])))
                                                  >>
S [594] accept AadlEvent via begin_priming
Q [595] << RxOKAY() and PB_DURATION_A() and begin_priming@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::rxpri.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::rxpri.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for rxpri

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::rxpri
By: reduce succession
P [595] << RxOKAY() and PB_DURATION_A() and begin_priming@now >>
S [596] assign la := iPCA_Types::LastAction::StartPriming
Q [597] << begin_priming@now and RxOKAY() and I[[Rate_Controller::la,now]] =
               LastAction::StartPriming and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::rxpri.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::rxpri.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for rxpri

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::rxpri
By: reduce succession
P [597] << begin_priming@now and RxOKAY() and I[[Rate_Controller::la,now]] =
               LastAction::StartPriming and PB_DURATION_A() >>
S [599] assign infusion_flow_rate.itm.value := iPCA_Properties::Prime_Rate
Q [600] << RxOKAY() and PB_DURATION_A() and PRIME_RATE() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::rxpri.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::rxpri.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for rxpri

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::rxpri
By: reduce succession
P [600] << RxOKAY() and PB_DURATION_A() and PRIME_RATE() and RATE_OUT() >>
S [601] send infusion_flow_rate.itm via infusion_flow_rate
Q [602] << RxOKAY() and PB_DURATION_A() and PRIME_RATE() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::rxpri.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::rxpri.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for rxpri

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::rxpri
By: reduce succession
P [602] << RxOKAY() and PB_DURATION_A() and PRIME_RATE() >>
S [603] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming
Q [604] << RxOKAY() and PB_DURATION_A() and PRIME_RATE() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::rxpri.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::rxpri.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for rxpri

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::rxpri
By: reduce succession
P [604] << RxOKAY() and PB_DURATION_A() and PRIME_RATE() and MODE_OUT() >>
S [605] send Pumping_Mode.itm via Pumping_Mode
Q [525] << PRIME_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::rxpri.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_end_priming.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for prd_end_priming

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::prd_end_priming
By: reduce succession
P [525] << (PRIME_RATE() and PB_DURATION_A())
           and (end_priming@now and (exists v~Item that
                                       v in I[[end_priming::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(Priming) ., now are
                  not ((end_priming@u and (exists v~Item that
                                             v in I[[end_priming::incomingBuffer::elements,u]]))
                                                 or TimedOut({begin_priming},6.0,u)
                                                 or (hw_detected_failure@u and (exists v~Item that
                                                       v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                           or
                                                           (stop_pumping_completely@u
                                                           and (exists v~Item that
                                                                 v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (pump_at_KVO_rate@u
                                                                     and (exists v~Item that
                                                                           v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                                               >>
S [615] accept AadlEvent via end_priming
Q [616] << PRIME_RATE() and PB_DURATION_A() and end_priming@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::prd_end_priming.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_end_priming.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for prd_end_priming

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::prd_end_priming
By: reduce succession
P [616] << PRIME_RATE() and PB_DURATION_A() and end_priming@now >>
S [618] assign la := iPCA_Types::LastAction::EndPriming
Q [619] << PB_DURATION_A() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::prd_end_priming.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_end_priming.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for prd_end_priming

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::prd_end_priming
By: reduce succession
P [619] << PB_DURATION_A() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
S [621] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [622] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::prd_end_priming.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_end_priming.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for prd_end_priming

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::prd_end_priming
By: reduce succession
P [622] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [623] send infusion_flow_rate.itm via infusion_flow_rate
Q [624] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::prd_end_priming.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_end_priming.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for prd_end_priming

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::prd_end_priming
By: reduce succession
P [624] << HALT() and PB_DURATION_A() >>
S [625] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [626] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::prd_end_priming.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_end_priming.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for prd_end_priming

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::prd_end_priming
By: reduce succession
P [626] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [627] send Pumping_Mode.itm via Pumping_Mode
Q [527] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::prd_end_priming.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_timeout.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for prd_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::prd_timeout
By: reduce succession
P [525] << (PRIME_RATE() and PB_DURATION_A())
           and TimedOut({begin_priming},6.0,now)
           and (forall u~Instant in birth(Priming) ., now are
                  not ((end_priming@u and (exists v~Item that
                                             v in I[[end_priming::incomingBuffer::elements,u]]))
                                                 or TimedOut({begin_priming},6.0,u)
                                                 or (hw_detected_failure@u and (exists v~Item that
                                                       v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                           or
                                                           (stop_pumping_completely@u
                                                           and (exists v~Item that
                                                                 v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (pump_at_KVO_rate@u
                                                                     and (exists v~Item that
                                                                           v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                                               >>
S [637] assign la := iPCA_Types::LastAction::EndPriming
Q [638] << PB_DURATION_A() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::prd_timeout.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_timeout.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for prd_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::prd_timeout
By: reduce succession
P [638] << PB_DURATION_A() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
S [640] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [641] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::prd_timeout.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_timeout.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for prd_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::prd_timeout
By: reduce succession
P [641] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [642] send infusion_flow_rate.itm via infusion_flow_rate
Q [643] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::prd_timeout.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_timeout.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for prd_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::prd_timeout
By: reduce succession
P [643] << HALT() and PB_DURATION_A() >>
S [644] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [645] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::prd_timeout.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_timeout.5

Rate_Controller.i: <<Q4>> S5 <<Q>> in sequential composition for prd_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::prd_timeout
By: reduce succession
P [645] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [646] send Pumping_Mode.itm via Pumping_Mode
Q [527] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::prd_timeout.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pri.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for pri

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pri
By: reduce succession
P [527] << (HALT() and PB_DURATION_A())
           and (begin_priming@now and (exists v~Item that
                                         v in I[[begin_priming::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(WaitForStart) ., now are
                  not ((begin_priming@u and (exists v~Item that
                                               v in I[[begin_priming::incomingBuffer::elements,u]]))
                                                   or (begin_infusion@u and (exists v~Item that
                                                         v in
                                                   I[[begin_infusion::incomingBuffer::elements,u]]))
                                                             or
                                                             (hw_detected_failure@u
                                                             and (exists v~Item that
                                                                   v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                                       or
                                                                       (stop_pumping_completely@u
                                                                       and (exists v~Item that
                                                                             v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                                 or
                                                                                 (pump_at_KVO_rate@u
                                                                                 and
                                                                                 (exists v~Item that
                                                                                       v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                                           or
                                                                                   (begin_flushing@u
                                                                                           and
                                                                                           (exists
                                                                                           v~Item
                                                                                           that
                                                                                                 v in
                                                 I[[begin_flushing::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [656] accept AadlEvent via begin_priming
Q [657] << HALT() and PB_DURATION_A() and begin_priming@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pri.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pri.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for pri

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pri
By: reduce succession
P [657] << HALT() and PB_DURATION_A() and begin_priming@now >>
S [658] assign la := iPCA_Types::LastAction::StartPriming
Q [659] << begin_priming@now and PB_DURATION_A() and I[[Rate_Controller::la,now]] =
               LastAction::StartPriming >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pri.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pri.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for pri

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pri
By: reduce succession
P [659] << begin_priming@now and PB_DURATION_A() and I[[Rate_Controller::la,now]] =
               LastAction::StartPriming >>
S [661] assign infusion_flow_rate.itm.value := iPCA_Properties::Prime_Rate
Q [662] << PRIME_RATE() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pri.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pri.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for pri

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pri
By: reduce succession
P [662] << PRIME_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [663] send infusion_flow_rate.itm via infusion_flow_rate
Q [664] << PRIME_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pri.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pri.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for pri

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pri
By: reduce succession
P [664] << PRIME_RATE() and PB_DURATION_A() >>
S [665] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming
Q [666] << PRIME_RATE() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pri.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pri.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for pri

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pri
By: reduce succession
P [666] << PRIME_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [667] send Pumping_Mode.itm via Pumping_Mode
Q [525] << PRIME_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pri.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::sap.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for sap

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::sap
By: reduce succession
P [527] << (HALT() and PB_DURATION_A())
           and (begin_infusion@now and (exists v~Item that
                                          v in I[[begin_infusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(WaitForStart) ., now are
                  not ((begin_priming@u and (exists v~Item that
                                               v in I[[begin_priming::incomingBuffer::elements,u]]))
                                                   or (begin_infusion@u and (exists v~Item that
                                                         v in
                                                   I[[begin_infusion::incomingBuffer::elements,u]]))
                                                             or
                                                             (hw_detected_failure@u
                                                             and (exists v~Item that
                                                                   v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                                       or
                                                                       (stop_pumping_completely@u
                                                                       and (exists v~Item that
                                                                             v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                                 or
                                                                                 (pump_at_KVO_rate@u
                                                                                 and
                                                                                 (exists v~Item that
                                                                                       v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                                           or
                                                                                   (begin_flushing@u
                                                                                           and
                                                                                           (exists
                                                                                           v~Item
                                                                                           that
                                                                                                 v in
                                                 I[[begin_flushing::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [677] accept AadlEvent via begin_infusion
Q [678] << HALT() and PB_DURATION_A() and begin_infusion@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::sap.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::sap.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for sap

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::sap
By: reduce succession
P [678] << HALT() and PB_DURATION_A() and begin_infusion@now >>
S [679] assign la := iPCA_Types::LastAction::StartButton
Q [680] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY()
               and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::sap.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::sap.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for sap

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::sap
By: reduce succession
P [680] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY()
               and PB_DURATION_A() >>
S [682] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [683] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::sap.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::sap.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for sap

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::sap
By: reduce succession
P [683] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
S [684] send infusion_flow_rate.itm via infusion_flow_rate
Q [685] << BASAL_RATE_A() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::sap.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::sap.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for sap

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::sap
By: reduce succession
P [685] << BASAL_RATE_A() and PB_DURATION_A() >>
S [686] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal
Q [687] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::sap.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::sap.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for sap

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::sap
By: reduce succession
P [687] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
S [688] send Pumping_Mode.itm via Pumping_Mode
Q [529] << BASAL_RATE_A() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::sap.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::patient_button.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for patient_button

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::patient_button
By: reduce succession
P [529] << (BASAL_RATE_A() and PB_DURATION_A())
           and (patient_request_not_too_soon@now and (exists v~Item that
                 v in I[[patient_request_not_too_soon::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpBasalRate) ., now are
                  not ((patient_request_not_too_soon@u and (exists v~Item that
                        v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                            or (cp_bolus_duration@u and (exists v~Item that
                                  v in I[[cp_bolus_duration::incomingBuffer::elements,u]]))
                                      or (cp_clinician_request_bolus@u and (exists v~Item that
                                            v in
                                       I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))
                                                or (hw_detected_failure@u and (exists v~Item that
                                                      v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                          or
                                                          (stop_pumping_completely@u
                                                          and (exists v~Item that
                                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (pump_at_KVO_rate@u
                                                                    and (exists v~Item that
                                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                              or
                                                                              (halt_infusion@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                                        or
                                                                                 (network_KVO_rate@u
                                                                                        and
                                                                                        (exists
                                                                                        v~Item that
                                                                                              v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [698] accept AadlEvent via patient_request_not_too_soon
Q [699] << BASAL_RATE_A() and PB_DURATION_A() and patient_request_not_too_soon@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::patient_button.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::patient_button.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for patient_button

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::patient_button
By: reduce succession
P [699] << BASAL_RATE_A() and PB_DURATION_A() and patient_request_not_too_soon@now >>
S [701] assign la := iPCA_Types::LastAction::PatientButton
Q [702] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::patient_button.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::patient_button.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for patient_button

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::patient_button
By: reduce succession
P [702] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and PB_DURATION_A() >>
S [704] assign infusion_flow_rate.itm.value :=
            if patient_bolus_rate.itm.value + basal_rate.itm.value - iPCA_Properties::Max_Rate <= 0.0 [SI::mL/SI::h]
            ? patient_bolus_rate.itm.value + basal_rate.itm.value else iPCA_Properties::Max_Rate
Q [707] << PB_RATE() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::patient_button.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::patient_button.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for patient_button

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::patient_button
By: reduce succession
P [707] << PB_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [708] send infusion_flow_rate.itm via infusion_flow_rate
Q [709] << PB_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::patient_button.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::patient_button.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for patient_button

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::patient_button
By: reduce succession
P [709] << PB_RATE() and PB_DURATION_A() >>
S [710] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Patient_Bolus
Q [711] << PB_RATE() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::patient_button.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::patient_button.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for patient_button

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::patient_button
By: reduce succession
P [711] << PB_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [712] send Pumping_Mode.itm via Pumping_Mode
Q [531] << PB_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::patient_button.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::vtbi_delivered.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for vtbi_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::vtbi_delivered
By: reduce succession
P [531] << (PB_RATE() and PB_DURATION_A())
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                    or (halt_infusion@u and (exists v~Item that
                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                              or
                                                              (network_KVO_rate@u
                                                              and (exists v~Item that
                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                        >>
S [722] assign la := iPCA_Types::LastAction::ResumeBasal
Q [723] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::vtbi_delivered.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::vtbi_delivered.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for vtbi_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::vtbi_delivered
By: reduce succession
P [723] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and PB_DURATION_A() >>
S [725] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [726] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::vtbi_delivered.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::vtbi_delivered.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for vtbi_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::vtbi_delivered
By: reduce succession
P [726] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
S [727] send infusion_flow_rate.itm via infusion_flow_rate
Q [728] << BASAL_RATE_A() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::vtbi_delivered.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::vtbi_delivered.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for vtbi_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::vtbi_delivered
By: reduce succession
P [728] << BASAL_RATE_A() and PB_DURATION_A() >>
S [729] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal
Q [730] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::vtbi_delivered.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::vtbi_delivered.5

Rate_Controller.i: <<Q4>> S5 <<Q>> in sequential composition for vtbi_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::vtbi_delivered
By: reduce succession
P [730] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
S [731] send Pumping_Mode.itm via Pumping_Mode
Q [529] << BASAL_RATE_A() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::vtbi_delivered.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::choose_duration.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for choose_duration

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::choose_duration
By: reduce succession
P [529] << (BASAL_RATE_A() and PB_DURATION_A())
           and (cp_bolus_duration@now and (exists v~Item that
                                             v in
                                              I[[cp_bolus_duration::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpBasalRate) ., now are
                  not ((patient_request_not_too_soon@u and (exists v~Item that
                        v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                            or (cp_bolus_duration@u and (exists v~Item that
                                  v in I[[cp_bolus_duration::incomingBuffer::elements,u]]))
                                      or (cp_clinician_request_bolus@u and (exists v~Item that
                                            v in
                                       I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))
                                                or (hw_detected_failure@u and (exists v~Item that
                                                      v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                          or
                                                          (stop_pumping_completely@u
                                                          and (exists v~Item that
                                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (pump_at_KVO_rate@u
                                                                    and (exists v~Item that
                                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                              or
                                                                              (halt_infusion@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                                        or
                                                                                 (network_KVO_rate@u
                                                                                        and
                                                                                        (exists
                                                                                        v~Item that
                                                                                              v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [741] accept AadlEvent via cp_bolus_duration
Q [742] << BASAL_RATE_A() and PB_DURATION_A() and cp_bolus_duration@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::choose_duration.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::choose_duration.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for choose_duration

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::choose_duration
By: reduce succession
P [742] << BASAL_RATE_A() and PB_DURATION_A() and cp_bolus_duration@now >>
S [744] assign square_duration := cp_bolus_duration.itm.value
Q [745] << BASAL_RATE_A() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::choose_duration.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_request.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for square_request

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_request
By: reduce succession
P [529] << (BASAL_RATE_A() and PB_DURATION_A())
           and (cp_clinician_request_bolus@now and (exists v~Item that
                 v in I[[cp_clinician_request_bolus::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpBasalRate) ., now are
                  not ((patient_request_not_too_soon@u and (exists v~Item that
                        v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                            or (cp_bolus_duration@u and (exists v~Item that
                                  v in I[[cp_bolus_duration::incomingBuffer::elements,u]]))
                                      or (cp_clinician_request_bolus@u and (exists v~Item that
                                            v in
                                       I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))
                                                or (hw_detected_failure@u and (exists v~Item that
                                                      v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                          or
                                                          (stop_pumping_completely@u
                                                          and (exists v~Item that
                                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (pump_at_KVO_rate@u
                                                                    and (exists v~Item that
                                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                              or
                                                                              (halt_infusion@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                                        or
                                                                                 (network_KVO_rate@u
                                                                                        and
                                                                                        (exists
                                                                                        v~Item that
                                                                                              v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [755] accept AadlEvent via cp_clinician_request_bolus
Q [756] << BASAL_RATE_A() and PB_DURATION_A() and cp_clinician_request_bolus@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_request.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Rate_Controller.i: <<Q1>> -> <<Q>> in sequential composition for square_request

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::square_request
By: reduce succession
P [756] << BASAL_RATE_A() and PB_DURATION_A() and cp_clinician_request_bolus@now >>
S [758] ->
Q [533] << BASAL_RATE_A() and PB_DURATION_A() >>
``` -/
theorem «square_request.2» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << square_request_2 : begin_infusion,patient_request_not_too_soon,cp_clinician_request_bolus,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (realOf(I[[Rate_Controller::square_duration,now]]) =
      realOf(I[[iPCA_Assertions::SQUARE_BOLUS_DURATION,now]])) and
      (begin_infusion@now implies ((I[[iPCA_Assertions::RxOKAY,now]] = true)))
      and (patient_request_not_too_soon@now implies (PATIENT_REQUEST_NOT_TOO_SOON(now)))
      and (at_max_drug_per_hour@now implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]])
      that (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >=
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
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Max_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::Maximum_Bolus_Duration,now]]) = 21600)
      and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = (1 / 3600000000)))
    implies
    (((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and (realOf(I[[Rate_Controller::pb_duration,now]]) = realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])) and cp_clinician_request_bolus@now)
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::StartButton or I[[Rate_Controller::la,now]] = LastAction::ResumeBasal
      or I[[Rate_Controller::la,now]] = LastAction::SquareBolusDone)
      and (realOf(I[[Rate_Controller::pb_duration,now]]) = realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-! ### Rate_Controller.i::square_refused.1

Rate_Controller.i: <<P>> S1 <<Q>> in sequential composition for square_refused

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_refused
By: reduce succession
P [533] << (BASAL_RATE_A() and PB_DURATION_A())
           and (((realOf(I[[Rate_Controller::square_duration,now]]) <= 0.0)
               or (realOf(I[[Rate_Controller::square_duration,now]]) <
               realOf(I[[minimum_time_between_bolus::itm::value,now]])))
               or (realOf(I[[Rate_Controller::square_duration,now]]) > 21600)) >>
S [769] send new AadlEvent() via bolus_refused
Q [529] << BASAL_RATE_A() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_refused.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_bolus.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for square_bolus

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_bolus
By: reduce succession
P [533] << (BASAL_RATE_A() and PB_DURATION_A())
           and (((realOf(I[[Rate_Controller::square_duration,now]]) > 0.0)
               and (realOf(I[[Rate_Controller::square_duration,now]]) >=
               realOf(I[[minimum_time_between_bolus::itm::value,now]])))
               and (realOf(I[[Rate_Controller::square_duration,now]]) <= 21600)) >>
S [781] assign square_remaining := square_duration / 1 [SI::s]
Q [782] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_bolus.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_bolus.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for square_bolus

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_bolus
By: reduce succession
P [782] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [783] assign tla := seconds(localClock.currentTime)
Q [784] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_bolus.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_bolus.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for square_bolus

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_bolus
By: reduce succession
P [784] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [785] assign la := iPCA_Types::LastAction::StartSquareBolus
Q [786] << I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus and PB_DURATION_A()
               and BOLUS_DURATION_IN_LIMITS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_bolus.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_bolus.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for square_bolus

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_bolus
By: reduce succession
P [786] << I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus and PB_DURATION_A()
               and BOLUS_DURATION_IN_LIMITS() >>
S [789] assign infusion_flow_rate.itm.value :=
            if vtbi.itm.value / square_duration + basal_rate.itm.value - iPCA_Properties::Max_Rate <= 0.0 [SI::mL/SI::h]
            ? vtbi.itm.value / square_duration + basal_rate.itm.value else iPCA_Properties::Max_Rate
Q [792] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_bolus.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_bolus.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for square_bolus

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_bolus
By: reduce succession
P [792] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>
S [794] send infusion_flow_rate.itm via infusion_flow_rate
Q [795] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_bolus.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_bolus.6

Rate_Controller.i: <<Q5>> S6 <<Q6>> in sequential composition for square_bolus

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_bolus
By: reduce succession
P [795] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [797] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Clinician_Bolus
Q [798] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_bolus.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_bolus.7

Rate_Controller.i: <<Q6>> S7 <<Q>> in sequential composition for square_bolus

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_bolus
By: reduce succession
P [798] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>
S [800] send Pumping_Mode.itm via Pumping_Mode
Q [535] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_bolus.7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_delivered.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for square_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_delivered
By: reduce succession
P [535] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
           and ElapsedSince(PumpCCBRate,realOf(I[[Rate_Controller::square_remaining,now]]),now)
           and (forall u~Instant in birth(PumpCCBRate) ., now are
                  not (ElapsedSince(PumpCCBRate,realOf(I[[Rate_Controller::square_remaining,u]]),u)
                      or (patient_request_not_too_soon@u and (exists v~Item that
                            v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                                or (hw_detected_failure@u and (exists v~Item that
                                      v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                          or (stop_pumping_completely@u and (exists v~Item that
                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                    or (pump_at_KVO_rate@u and (exists v~Item that
                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                              or
                                                              (halt_infusion@u
                                                              and (exists v~Item that
                                                                    v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                        or
                                                                        (network_KVO_rate@u
                                                                        and (exists v~Item that
                                                                              v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                  >>
S [810] assign la := iPCA_Types::LastAction::ResumeBasal
Q [811] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_delivered.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_delivered.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for square_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_delivered
By: reduce succession
P [811] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and PB_DURATION_A() >>
S [813] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [814] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_delivered.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_delivered.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for square_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_delivered
By: reduce succession
P [814] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
S [815] send infusion_flow_rate.itm via infusion_flow_rate
Q [816] << BASAL_RATE_A() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_delivered.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_delivered.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for square_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_delivered
By: reduce succession
P [816] << BASAL_RATE_A() and PB_DURATION_A() >>
S [817] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal
Q [818] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_delivered.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_delivered.5

Rate_Controller.i: <<Q4>> S5 <<Q>> in sequential composition for square_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_delivered
By: reduce succession
P [818] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
S [819] send Pumping_Mode.itm via Pumping_Mode
Q [529] << BASAL_RATE_A() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_delivered.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for pb_square

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square
By: reduce succession
P [535] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
           and (patient_request_not_too_soon@now and (exists v~Item that
                 v in I[[patient_request_not_too_soon::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpCCBRate) ., now are
                  not (ElapsedSince(PumpCCBRate,realOf(I[[Rate_Controller::square_remaining,u]]),u)
                      or (patient_request_not_too_soon@u and (exists v~Item that
                            v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                                or (hw_detected_failure@u and (exists v~Item that
                                      v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                          or (stop_pumping_completely@u and (exists v~Item that
                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                    or (pump_at_KVO_rate@u and (exists v~Item that
                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                              or
                                                              (halt_infusion@u
                                                              and (exists v~Item that
                                                                    v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                        or
                                                                        (network_KVO_rate@u
                                                                        and (exists v~Item that
                                                                              v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                  >>
S [829] accept AadlEvent via patient_request_not_too_soon
Q [830] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS()
               and patient_request_not_too_soon@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for pb_square

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square
By: reduce succession
P [830] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS()
               and patient_request_not_too_soon@now >>
S [833] assign square_remaining :=
            (square_remaining - (seconds(localClock.currentTime) - tla)) as Domain::DurationInSeconds
Q [835] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for pb_square

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square
By: reduce succession
P [835] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [836] assign la := iPCA_Types::LastAction::PatientButton
Q [837] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and PB_DURATION_A()
               and BOLUS_DURATION_IN_LIMITS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for pb_square

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square
By: reduce succession
P [837] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and PB_DURATION_A()
               and BOLUS_DURATION_IN_LIMITS() >>
S [840] assign infusion_flow_rate.itm.value :=
            if patient_bolus_rate.itm.value + basal_rate.itm.value - iPCA_Properties::Max_Rate <= 0.0 [SI::mL/SI::h]
            ? patient_bolus_rate.itm.value + basal_rate.itm.value else iPCA_Properties::Max_Rate
Q [843] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for pb_square

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square
By: reduce succession
P [843] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>
S [845] send infusion_flow_rate.itm via infusion_flow_rate
Q [846] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square.6

Rate_Controller.i: <<Q5>> S6 <<Q6>> in sequential composition for pb_square

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square
By: reduce succession
P [846] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [848] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Patient_Bolus
Q [849] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square.7

Rate_Controller.i: <<Q6>> S7 <<Q>> in sequential composition for pb_square

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square
By: reduce succession
P [849] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>
S [851] send Pumping_Mode.itm via Pumping_Mode
Q [538] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square.7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square_delivered.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for pb_square_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square_delivered
By: reduce succession
P [538] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                    or (halt_infusion@u and (exists v~Item that
                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                              or
                                                              (network_KVO_rate@u
                                                              and (exists v~Item that
                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                        >>
S [861] assign tla := seconds(localClock.currentTime)
Q [862] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square_delivered.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square_delivered.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for pb_square_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square_delivered
By: reduce succession
P [862] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [863] assign la := iPCA_Types::LastAction::ResumeSquareBolus
Q [864] << I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus and PB_DURATION_A()
               and BOLUS_DURATION_IN_LIMITS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square_delivered.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square_delivered.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for pb_square_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square_delivered
By: reduce succession
P [864] << I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus and PB_DURATION_A()
               and BOLUS_DURATION_IN_LIMITS() >>
S [867] assign infusion_flow_rate.itm.value :=
            if vtbi.itm.value / square_duration + basal_rate.itm.value - iPCA_Properties::Max_Rate <= 0.0 [SI::mL/SI::h]
            ? vtbi.itm.value / square_duration + basal_rate.itm.value else iPCA_Properties::Max_Rate
Q [870] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square_delivered.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square_delivered.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for pb_square_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square_delivered
By: reduce succession
P [870] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>
S [872] send infusion_flow_rate.itm via infusion_flow_rate
Q [873] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square_delivered.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square_delivered.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for pb_square_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square_delivered
By: reduce succession
P [873] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [875] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Clinician_Bolus
Q [876] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square_delivered.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square_delivered.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for pb_square_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square_delivered
By: reduce succession
P [876] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>
S [878] send Pumping_Mode.itm via Pumping_Mode
Q [535] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square_delivered.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_ButtonDuringSquare_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure
By: reduce succession
P [538] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                    or (halt_infusion@u and (exists v~Item that
                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                              or
                                                              (network_KVO_rate@u
                                                              and (exists v~Item that
                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                        >>
S [888] accept AadlEvent via hw_detected_failure
Q [889] << PB_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_halt_ButtonDuringSquare_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure
By: reduce succession
P [889] << PB_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
S [891] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [892] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_halt_ButtonDuringSquare_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure
By: reduce succession
P [892] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [894] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [895] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_halt_ButtonDuringSquare_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure
By: reduce succession
P [895] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [896] send infusion_flow_rate.itm via infusion_flow_rate
Q [897] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_halt_ButtonDuringSquare_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure
By: reduce succession
P [897] << HALT() and PB_DURATION_A() >>
S [898] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [899] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_halt_ButtonDuringSquare_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure
By: reduce succession
P [899] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [900] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_ButtonDuringSquare_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely
By: reduce succession
P [538] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                    or (halt_infusion@u and (exists v~Item that
                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                              or
                                                              (network_KVO_rate@u
                                                              and (exists v~Item that
                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                        >>
S [910] accept AadlEvent via stop_pumping_completely
Q [911] << PB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_halt_ButtonDuringSquare_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely
By: reduce succession
P [911] << PB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
S [913] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [914] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_halt_ButtonDuringSquare_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely
By: reduce succession
P [914] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [916] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [917] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_halt_ButtonDuringSquare_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely
By: reduce succession
P [917] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [918] send infusion_flow_rate.itm via infusion_flow_rate
Q [919] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_halt_ButtonDuringSquare_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely
By: reduce succession
P [919] << HALT() and PB_DURATION_A() >>
S [920] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [921] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_halt_ButtonDuringSquare_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely
By: reduce succession
P [921] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [922] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_PumpCCBRate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure
By: reduce succession
P [535] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
           and (hw_detected_failure@now and (exists v~Item that
                                               v in
                                            I[[hw_detected_failure::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpCCBRate) ., now are
                  not (ElapsedSince(PumpCCBRate,realOf(I[[Rate_Controller::square_remaining,u]]),u)
                      or (patient_request_not_too_soon@u and (exists v~Item that
                            v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                                or (hw_detected_failure@u and (exists v~Item that
                                      v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                          or (stop_pumping_completely@u and (exists v~Item that
                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                    or (pump_at_KVO_rate@u and (exists v~Item that
                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                              or
                                                              (halt_infusion@u
                                                              and (exists v~Item that
                                                                    v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                        or
                                                                        (network_KVO_rate@u
                                                                        and (exists v~Item that
                                                                              v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                  >>
S [932] accept AadlEvent via hw_detected_failure
Q [933] << CCB_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_halt_PumpCCBRate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure
By: reduce succession
P [933] << CCB_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
S [935] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [936] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_halt_PumpCCBRate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure
By: reduce succession
P [936] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [938] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [939] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_halt_PumpCCBRate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure
By: reduce succession
P [939] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [940] send infusion_flow_rate.itm via infusion_flow_rate
Q [941] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_halt_PumpCCBRate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure
By: reduce succession
P [941] << HALT() and PB_DURATION_A() >>
S [942] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [943] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_halt_PumpCCBRate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure
By: reduce succession
P [943] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [944] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_PumpCCBRate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely
By: reduce succession
P [535] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
           and (stop_pumping_completely@now and (exists v~Item that
                 v in I[[stop_pumping_completely::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpCCBRate) ., now are
                  not (ElapsedSince(PumpCCBRate,realOf(I[[Rate_Controller::square_remaining,u]]),u)
                      or (patient_request_not_too_soon@u and (exists v~Item that
                            v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                                or (hw_detected_failure@u and (exists v~Item that
                                      v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                          or (stop_pumping_completely@u and (exists v~Item that
                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                    or (pump_at_KVO_rate@u and (exists v~Item that
                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                              or
                                                              (halt_infusion@u
                                                              and (exists v~Item that
                                                                    v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                        or
                                                                        (network_KVO_rate@u
                                                                        and (exists v~Item that
                                                                              v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                  >>
S [954] accept AadlEvent via stop_pumping_completely
Q [955] << CCB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_halt_PumpCCBRate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely
By: reduce succession
P [955] << CCB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
S [957] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [958] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_halt_PumpCCBRate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely
By: reduce succession
P [958] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [960] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [961] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_halt_PumpCCBRate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely
By: reduce succession
P [961] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [962] send infusion_flow_rate.itm via infusion_flow_rate
Q [963] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_halt_PumpCCBRate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely
By: reduce succession
P [963] << HALT() and PB_DURATION_A() >>
S [964] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [965] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_halt_PumpCCBRate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely
By: reduce succession
P [965] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [966] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_PumpBasalRate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure
By: reduce succession
P [529] << (BASAL_RATE_A() and PB_DURATION_A())
           and (hw_detected_failure@now and (exists v~Item that
                                               v in
                                            I[[hw_detected_failure::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpBasalRate) ., now are
                  not ((patient_request_not_too_soon@u and (exists v~Item that
                        v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                            or (cp_bolus_duration@u and (exists v~Item that
                                  v in I[[cp_bolus_duration::incomingBuffer::elements,u]]))
                                      or (cp_clinician_request_bolus@u and (exists v~Item that
                                            v in
                                       I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))
                                                or (hw_detected_failure@u and (exists v~Item that
                                                      v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                          or
                                                          (stop_pumping_completely@u
                                                          and (exists v~Item that
                                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (pump_at_KVO_rate@u
                                                                    and (exists v~Item that
                                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                              or
                                                                              (halt_infusion@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                                        or
                                                                                 (network_KVO_rate@u
                                                                                        and
                                                                                        (exists
                                                                                        v~Item that
                                                                                              v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [976] accept AadlEvent via hw_detected_failure
Q [977] << BASAL_RATE_A() and PB_DURATION_A() and hw_detected_failure@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_halt_PumpBasalRate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure
By: reduce succession
P [977] << BASAL_RATE_A() and PB_DURATION_A() and hw_detected_failure@now >>
S [979] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [980] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_halt_PumpBasalRate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure
By: reduce succession
P [980] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [982] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [983] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_halt_PumpBasalRate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure
By: reduce succession
P [983] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [984] send infusion_flow_rate.itm via infusion_flow_rate
Q [985] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_halt_PumpBasalRate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure
By: reduce succession
P [985] << HALT() and PB_DURATION_A() >>
S [986] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [987] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_halt_PumpBasalRate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure
By: reduce succession
P [987] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [988] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_PumpBasalRate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely
By: reduce succession
P [529] << (BASAL_RATE_A() and PB_DURATION_A())
           and (stop_pumping_completely@now and (exists v~Item that
                 v in I[[stop_pumping_completely::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpBasalRate) ., now are
                  not ((patient_request_not_too_soon@u and (exists v~Item that
                        v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                            or (cp_bolus_duration@u and (exists v~Item that
                                  v in I[[cp_bolus_duration::incomingBuffer::elements,u]]))
                                      or (cp_clinician_request_bolus@u and (exists v~Item that
                                            v in
                                       I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))
                                                or (hw_detected_failure@u and (exists v~Item that
                                                      v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                          or
                                                          (stop_pumping_completely@u
                                                          and (exists v~Item that
                                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (pump_at_KVO_rate@u
                                                                    and (exists v~Item that
                                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                              or
                                                                              (halt_infusion@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                                        or
                                                                                 (network_KVO_rate@u
                                                                                        and
                                                                                        (exists
                                                                                        v~Item that
                                                                                              v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [998] accept AadlEvent via stop_pumping_completely
Q [999] << BASAL_RATE_A() and PB_DURATION_A() and stop_pumping_completely@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_halt_PumpBasalRate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely
By: reduce succession
P [999] << BASAL_RATE_A() and PB_DURATION_A() and stop_pumping_completely@now >>
S [1001] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1002] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_halt_PumpBasalRate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely
By: reduce succession
P [1002] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1004] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1005] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_halt_PumpBasalRate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely
By: reduce succession
P [1005] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1006] send infusion_flow_rate.itm via infusion_flow_rate
Q [1007] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_halt_PumpBasalRate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely
By: reduce succession
P [1007] << HALT() and PB_DURATION_A() >>
S [1008] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1009] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_halt_PumpBasalRate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely
By: reduce succession
P [1009] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1010] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_PumpPatientButtonVTBI_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure
By: reduce succession
P [531] << (PB_RATE() and PB_DURATION_A())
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                    or (halt_infusion@u and (exists v~Item that
                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                              or
                                                              (network_KVO_rate@u
                                                              and (exists v~Item that
                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                        >>
S [1020] accept AadlEvent via hw_detected_failure
Q [1021] << PB_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_halt_PumpPatientButtonVTBI_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure
By: reduce succession
P [1021] << PB_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
S [1023] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1024] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_halt_PumpPatientButtonVTBI_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure
By: reduce succession
P [1024] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1026] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1027] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_halt_PumpPatientButtonVTBI_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure
By: reduce succession
P [1027] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1028] send infusion_flow_rate.itm via infusion_flow_rate
Q [1029] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_halt_PumpPatientButtonVTBI_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure
By: reduce succession
P [1029] << HALT() and PB_DURATION_A() >>
S [1030] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1031] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_halt_PumpPatientButtonVTBI_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure
By: reduce succession
P [1031] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1032] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely
By: reduce succession
P [531] << (PB_RATE() and PB_DURATION_A())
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                    or (halt_infusion@u and (exists v~Item that
                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                              or
                                                              (network_KVO_rate@u
                                                              and (exists v~Item that
                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                        >>
S [1042] accept AadlEvent via stop_pumping_completely
Q [1043] << PB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely
By: reduce succession
P [1043] << PB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
S [1045] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1046] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely
By: reduce succession
P [1046] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1048] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1049] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely
By: reduce succession
P [1049] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1050] send infusion_flow_rate.itm via infusion_flow_rate
Q [1051] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely
By: reduce succession
P [1051] << HALT() and PB_DURATION_A() >>
S [1052] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1053] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely
By: reduce succession
P [1053] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1054] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_ButtonDuringSquare.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_kvo_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_ButtonDuringSquare
By: reduce succession
P [538] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                    or (halt_infusion@u and (exists v~Item that
                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                              or
                                                              (network_KVO_rate@u
                                                              and (exists v~Item that
                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                        >>
S [1064] accept AadlEvent via pump_at_KVO_rate
Q [1065] << PB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_ButtonDuringSquare.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_ButtonDuringSquare.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_kvo_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_ButtonDuringSquare
By: reduce succession
P [1065] << PB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1067] assign la := iPCA_Types::LastAction::KVOalarm
Q [1068] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_ButtonDuringSquare.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_ButtonDuringSquare.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_kvo_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_ButtonDuringSquare
By: reduce succession
P [1068] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
S [1070] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1071] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_ButtonDuringSquare.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_ButtonDuringSquare.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_kvo_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_ButtonDuringSquare
By: reduce succession
P [1071] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1072] send infusion_flow_rate.itm via infusion_flow_rate
Q [1073] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_ButtonDuringSquare.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_ButtonDuringSquare.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_kvo_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_ButtonDuringSquare
By: reduce succession
P [1073] << KVO_RATE() and PB_DURATION_A() >>
S [1074] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1075] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_ButtonDuringSquare.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_ButtonDuringSquare.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_kvo_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_ButtonDuringSquare
By: reduce succession
P [1075] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1076] send Pumping_Mode.itm via Pumping_Mode
Q [541] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_ButtonDuringSquare.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpCCBRate.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_kvo_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpCCBRate
By: reduce succession
P [535] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
           and (pump_at_KVO_rate@now and (exists v~Item that
                                            v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpCCBRate) ., now are
                  not (ElapsedSince(PumpCCBRate,realOf(I[[Rate_Controller::square_remaining,u]]),u)
                      or (patient_request_not_too_soon@u and (exists v~Item that
                            v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                                or (hw_detected_failure@u and (exists v~Item that
                                      v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                          or (stop_pumping_completely@u and (exists v~Item that
                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                    or (pump_at_KVO_rate@u and (exists v~Item that
                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                              or
                                                              (halt_infusion@u
                                                              and (exists v~Item that
                                                                    v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                        or
                                                                        (network_KVO_rate@u
                                                                        and (exists v~Item that
                                                                              v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                  >>
S [1086] accept AadlEvent via pump_at_KVO_rate
Q [1087] << CCB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpCCBRate.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpCCBRate.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_kvo_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpCCBRate
By: reduce succession
P [1087] << CCB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1089] assign la := iPCA_Types::LastAction::KVOalarm
Q [1090] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpCCBRate.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpCCBRate.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_kvo_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpCCBRate
By: reduce succession
P [1090] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
S [1092] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1093] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpCCBRate.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpCCBRate.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_kvo_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpCCBRate
By: reduce succession
P [1093] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1094] send infusion_flow_rate.itm via infusion_flow_rate
Q [1095] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpCCBRate.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpCCBRate.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_kvo_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpCCBRate
By: reduce succession
P [1095] << KVO_RATE() and PB_DURATION_A() >>
S [1096] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1097] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpCCBRate.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpCCBRate.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_kvo_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpCCBRate
By: reduce succession
P [1097] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1098] send Pumping_Mode.itm via Pumping_Mode
Q [541] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpCCBRate.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpBasalRate.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_kvo_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpBasalRate
By: reduce succession
P [529] << (BASAL_RATE_A() and PB_DURATION_A())
           and (pump_at_KVO_rate@now and (exists v~Item that
                                            v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpBasalRate) ., now are
                  not ((patient_request_not_too_soon@u and (exists v~Item that
                        v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                            or (cp_bolus_duration@u and (exists v~Item that
                                  v in I[[cp_bolus_duration::incomingBuffer::elements,u]]))
                                      or (cp_clinician_request_bolus@u and (exists v~Item that
                                            v in
                                       I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))
                                                or (hw_detected_failure@u and (exists v~Item that
                                                      v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                          or
                                                          (stop_pumping_completely@u
                                                          and (exists v~Item that
                                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (pump_at_KVO_rate@u
                                                                    and (exists v~Item that
                                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                              or
                                                                              (halt_infusion@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                                        or
                                                                                 (network_KVO_rate@u
                                                                                        and
                                                                                        (exists
                                                                                        v~Item that
                                                                                              v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1108] accept AadlEvent via pump_at_KVO_rate
Q [1109] << BASAL_RATE_A() and PB_DURATION_A() and pump_at_KVO_rate@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpBasalRate.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpBasalRate.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_kvo_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpBasalRate
By: reduce succession
P [1109] << BASAL_RATE_A() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1111] assign la := iPCA_Types::LastAction::KVOalarm
Q [1112] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpBasalRate.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpBasalRate.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_kvo_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpBasalRate
By: reduce succession
P [1112] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
S [1114] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1115] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpBasalRate.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpBasalRate.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_kvo_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpBasalRate
By: reduce succession
P [1115] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1116] send infusion_flow_rate.itm via infusion_flow_rate
Q [1117] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpBasalRate.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpBasalRate.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_kvo_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpBasalRate
By: reduce succession
P [1117] << KVO_RATE() and PB_DURATION_A() >>
S [1118] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1119] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpBasalRate.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpBasalRate.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_kvo_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpBasalRate
By: reduce succession
P [1119] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1120] send Pumping_Mode.itm via Pumping_Mode
Q [541] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpBasalRate.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_kvo_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI
By: reduce succession
P [531] << (PB_RATE() and PB_DURATION_A())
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                    or (halt_infusion@u and (exists v~Item that
                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                              or
                                                              (network_KVO_rate@u
                                                              and (exists v~Item that
                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                        >>
S [1130] accept AadlEvent via pump_at_KVO_rate
Q [1131] << PB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_kvo_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI
By: reduce succession
P [1131] << PB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1133] assign la := iPCA_Types::LastAction::KVOalarm
Q [1134] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_kvo_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI
By: reduce succession
P [1134] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
S [1136] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1137] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_kvo_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI
By: reduce succession
P [1137] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1138] send infusion_flow_rate.itm via infusion_flow_rate
Q [1139] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_kvo_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI
By: reduce succession
P [1139] << KVO_RATE() and PB_DURATION_A() >>
S [1140] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1141] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_kvo_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI
By: reduce succession
P [1141] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1142] send Pumping_Mode.itm via Pumping_Mode
Q [541] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpBasalRate.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for stop_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpBasalRate
By: reduce succession
P [529] << (BASAL_RATE_A() and PB_DURATION_A())
           and (halt_infusion@now and (exists v~Item that
                                         v in I[[halt_infusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpBasalRate) ., now are
                  not ((patient_request_not_too_soon@u and (exists v~Item that
                        v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                            or (cp_bolus_duration@u and (exists v~Item that
                                  v in I[[cp_bolus_duration::incomingBuffer::elements,u]]))
                                      or (cp_clinician_request_bolus@u and (exists v~Item that
                                            v in
                                       I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))
                                                or (hw_detected_failure@u and (exists v~Item that
                                                      v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                          or
                                                          (stop_pumping_completely@u
                                                          and (exists v~Item that
                                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (pump_at_KVO_rate@u
                                                                    and (exists v~Item that
                                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                              or
                                                                              (halt_infusion@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                                        or
                                                                                 (network_KVO_rate@u
                                                                                        and
                                                                                        (exists
                                                                                        v~Item that
                                                                                              v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1152] accept AadlEvent via halt_infusion
Q [1153] << BASAL_RATE_A() and PB_DURATION_A() and halt_infusion@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpBasalRate.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpBasalRate.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for stop_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpBasalRate
By: reduce succession
P [1153] << BASAL_RATE_A() and PB_DURATION_A() and halt_infusion@now >>
S [1155] assign la := iPCA_Types::LastAction::StopButton
Q [1156] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpBasalRate.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpBasalRate.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for stop_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpBasalRate
By: reduce succession
P [1156] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
S [1158] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1159] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpBasalRate.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpBasalRate.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for stop_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpBasalRate
By: reduce succession
P [1159] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1160] send infusion_flow_rate.itm via infusion_flow_rate
Q [1161] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpBasalRate.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpBasalRate.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for stop_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpBasalRate
By: reduce succession
P [1161] << HALT() and PB_DURATION_A() >>
S [1162] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1163] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpBasalRate.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpBasalRate.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for stop_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpBasalRate
By: reduce succession
P [1163] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1164] send Pumping_Mode.itm via Pumping_Mode
Q [527] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpBasalRate.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpPatientButtonVTBI.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for stop_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpPatientButtonVTBI
By: reduce succession
P [531] << (PB_RATE() and PB_DURATION_A())
           and (halt_infusion@now and (exists v~Item that
                                         v in I[[halt_infusion::incomingBuffer::elements,now]]))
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                    or (halt_infusion@u and (exists v~Item that
                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                              or
                                                              (network_KVO_rate@u
                                                              and (exists v~Item that
                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                        >>
S [1174] accept AadlEvent via halt_infusion
Q [1175] << PB_RATE() and PB_DURATION_A() and halt_infusion@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpPatientButtonVTBI.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpPatientButtonVTBI.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for stop_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpPatientButtonVTBI
By: reduce succession
P [1175] << PB_RATE() and PB_DURATION_A() and halt_infusion@now >>
S [1177] assign la := iPCA_Types::LastAction::StopButton
Q [1178] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpPatientButtonVTBI.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpPatientButtonVTBI.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for stop_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpPatientButtonVTBI
By: reduce succession
P [1178] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
S [1180] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1181] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpPatientButtonVTBI.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpPatientButtonVTBI.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for stop_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpPatientButtonVTBI
By: reduce succession
P [1181] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1182] send infusion_flow_rate.itm via infusion_flow_rate
Q [1183] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpPatientButtonVTBI.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpPatientButtonVTBI.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for stop_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpPatientButtonVTBI
By: reduce succession
P [1183] << HALT() and PB_DURATION_A() >>
S [1184] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1185] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpPatientButtonVTBI.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpPatientButtonVTBI.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for stop_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpPatientButtonVTBI
By: reduce succession
P [1185] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1186] send Pumping_Mode.itm via Pumping_Mode
Q [527] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpPatientButtonVTBI.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpCCBRate.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for stop_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpCCBRate
By: reduce succession
P [535] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
           and (halt_infusion@now and (exists v~Item that
                                         v in I[[halt_infusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpCCBRate) ., now are
                  not (ElapsedSince(PumpCCBRate,realOf(I[[Rate_Controller::square_remaining,u]]),u)
                      or (patient_request_not_too_soon@u and (exists v~Item that
                            v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                                or (hw_detected_failure@u and (exists v~Item that
                                      v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                          or (stop_pumping_completely@u and (exists v~Item that
                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                    or (pump_at_KVO_rate@u and (exists v~Item that
                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                              or
                                                              (halt_infusion@u
                                                              and (exists v~Item that
                                                                    v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                        or
                                                                        (network_KVO_rate@u
                                                                        and (exists v~Item that
                                                                              v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                  >>
S [1196] accept AadlEvent via halt_infusion
Q [1197] << CCB_RATE() and PB_DURATION_A() and halt_infusion@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpCCBRate.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpCCBRate.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for stop_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpCCBRate
By: reduce succession
P [1197] << CCB_RATE() and PB_DURATION_A() and halt_infusion@now >>
S [1199] assign la := iPCA_Types::LastAction::StopButton
Q [1200] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpCCBRate.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpCCBRate.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for stop_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpCCBRate
By: reduce succession
P [1200] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
S [1202] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1203] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpCCBRate.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpCCBRate.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for stop_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpCCBRate
By: reduce succession
P [1203] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1204] send infusion_flow_rate.itm via infusion_flow_rate
Q [1205] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpCCBRate.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpCCBRate.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for stop_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpCCBRate
By: reduce succession
P [1205] << HALT() and PB_DURATION_A() >>
S [1206] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1207] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpCCBRate.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpCCBRate.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for stop_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpCCBRate
By: reduce succession
P [1207] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1208] send Pumping_Mode.itm via Pumping_Mode
Q [527] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpCCBRate.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_ButtonDuringSquare.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for stop_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_ButtonDuringSquare
By: reduce succession
P [538] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
           and (halt_infusion@now and (exists v~Item that
                                         v in I[[halt_infusion::incomingBuffer::elements,now]]))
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                    or (halt_infusion@u and (exists v~Item that
                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                              or
                                                              (network_KVO_rate@u
                                                              and (exists v~Item that
                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                        >>
S [1218] accept AadlEvent via halt_infusion
Q [1219] << PB_RATE() and PB_DURATION_A() and halt_infusion@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_ButtonDuringSquare.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_ButtonDuringSquare.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for stop_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_ButtonDuringSquare
By: reduce succession
P [1219] << PB_RATE() and PB_DURATION_A() and halt_infusion@now >>
S [1221] assign la := iPCA_Types::LastAction::StopButton
Q [1222] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_ButtonDuringSquare.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_ButtonDuringSquare.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for stop_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_ButtonDuringSquare
By: reduce succession
P [1222] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
S [1224] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1225] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_ButtonDuringSquare.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_ButtonDuringSquare.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for stop_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_ButtonDuringSquare
By: reduce succession
P [1225] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1226] send infusion_flow_rate.itm via infusion_flow_rate
Q [1227] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_ButtonDuringSquare.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_ButtonDuringSquare.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for stop_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_ButtonDuringSquare
By: reduce succession
P [1227] << HALT() and PB_DURATION_A() >>
S [1228] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1229] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_ButtonDuringSquare.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_ButtonDuringSquare.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for stop_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_ButtonDuringSquare
By: reduce succession
P [1229] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1230] send Pumping_Mode.itm via Pumping_Mode
Q [527] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_ButtonDuringSquare.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpKVORate.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for stop_PumpKVORate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpKVORate
By: reduce succession
P [541] << (KVO_RATE() and PB_DURATION_A())
           and (halt_infusion@now and (exists v~Item that
                                         v in I[[halt_infusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpKVORate) ., now are
                  not ((halt_infusion@u and (exists v~Item that
                                               v in I[[halt_infusion::incomingBuffer::elements,u]]))
                                                   or (hw_detected_failure@u and (exists v~Item that
                                                         v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                             or
                                                             (stop_pumping_completely@u
                                                             and (exists v~Item that
                                                                   v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                       >>
S [1240] accept AadlEvent via halt_infusion
Q [1241] << KVO_RATE() and PB_DURATION_A() and halt_infusion@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpKVORate.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpKVORate.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for stop_PumpKVORate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpKVORate
By: reduce succession
P [1241] << KVO_RATE() and PB_DURATION_A() and halt_infusion@now >>
S [1243] assign la := iPCA_Types::LastAction::StopButton
Q [1244] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpKVORate.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpKVORate.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for stop_PumpKVORate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpKVORate
By: reduce succession
P [1244] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
S [1246] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1247] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpKVORate.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpKVORate.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for stop_PumpKVORate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpKVORate
By: reduce succession
P [1247] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1248] send infusion_flow_rate.itm via infusion_flow_rate
Q [1249] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpKVORate.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpKVORate.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for stop_PumpKVORate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpKVORate
By: reduce succession
P [1249] << HALT() and PB_DURATION_A() >>
S [1250] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1251] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpKVORate.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpKVORate.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for stop_PumpKVORate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpKVORate
By: reduce succession
P [1251] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1252] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpKVORate.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_WaitForStart_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure
By: reduce succession
P [527] << (HALT() and PB_DURATION_A())
           and (hw_detected_failure@now and (exists v~Item that
                                               v in
                                            I[[hw_detected_failure::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(WaitForStart) ., now are
                  not ((begin_priming@u and (exists v~Item that
                                               v in I[[begin_priming::incomingBuffer::elements,u]]))
                                                   or (begin_infusion@u and (exists v~Item that
                                                         v in
                                                   I[[begin_infusion::incomingBuffer::elements,u]]))
                                                             or
                                                             (hw_detected_failure@u
                                                             and (exists v~Item that
                                                                   v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                                       or
                                                                       (stop_pumping_completely@u
                                                                       and (exists v~Item that
                                                                             v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                                 or
                                                                                 (pump_at_KVO_rate@u
                                                                                 and
                                                                                 (exists v~Item that
                                                                                       v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                                           or
                                                                                   (begin_flushing@u
                                                                                           and
                                                                                           (exists
                                                                                           v~Item
                                                                                           that
                                                                                                 v in
                                                 I[[begin_flushing::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1262] accept AadlEvent via hw_detected_failure
Q [1263] << HALT() and PB_DURATION_A() and hw_detected_failure@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_halt_WaitForStart_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure
By: reduce succession
P [1263] << HALT() and PB_DURATION_A() and hw_detected_failure@now >>
S [1265] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1266] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_halt_WaitForStart_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure
By: reduce succession
P [1266] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1268] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1269] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_halt_WaitForStart_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure
By: reduce succession
P [1269] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1270] send infusion_flow_rate.itm via infusion_flow_rate
Q [1271] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_halt_WaitForStart_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure
By: reduce succession
P [1271] << HALT() and PB_DURATION_A() >>
S [1272] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1273] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_halt_WaitForStart_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure
By: reduce succession
P [1273] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1274] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_WaitForStart_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely
By: reduce succession
P [527] << (HALT() and PB_DURATION_A())
           and (stop_pumping_completely@now and (exists v~Item that
                 v in I[[stop_pumping_completely::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(WaitForStart) ., now are
                  not ((begin_priming@u and (exists v~Item that
                                               v in I[[begin_priming::incomingBuffer::elements,u]]))
                                                   or (begin_infusion@u and (exists v~Item that
                                                         v in
                                                   I[[begin_infusion::incomingBuffer::elements,u]]))
                                                             or
                                                             (hw_detected_failure@u
                                                             and (exists v~Item that
                                                                   v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                                       or
                                                                       (stop_pumping_completely@u
                                                                       and (exists v~Item that
                                                                             v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                                 or
                                                                                 (pump_at_KVO_rate@u
                                                                                 and
                                                                                 (exists v~Item that
                                                                                       v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                                           or
                                                                                   (begin_flushing@u
                                                                                           and
                                                                                           (exists
                                                                                           v~Item
                                                                                           that
                                                                                                 v in
                                                 I[[begin_flushing::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1284] accept AadlEvent via stop_pumping_completely
Q [1285] << HALT() and PB_DURATION_A() and stop_pumping_completely@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_halt_WaitForStart_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely
By: reduce succession
P [1285] << HALT() and PB_DURATION_A() and stop_pumping_completely@now >>
S [1287] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1288] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_halt_WaitForStart_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely
By: reduce succession
P [1288] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1290] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1291] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_halt_WaitForStart_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely
By: reduce succession
P [1291] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1292] send infusion_flow_rate.itm via infusion_flow_rate
Q [1293] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_halt_WaitForStart_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely
By: reduce succession
P [1293] << HALT() and PB_DURATION_A() >>
S [1294] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1295] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_halt_WaitForStart_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely
By: reduce succession
P [1295] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1296] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Priming_hw_detected_failure.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_Priming_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Priming_hw_detected_failure
By: reduce succession
P [525] << (PRIME_RATE() and PB_DURATION_A())
           and (hw_detected_failure@now and (exists v~Item that
                                               v in
                                            I[[hw_detected_failure::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(Priming) ., now are
                  not ((end_priming@u and (exists v~Item that
                                             v in I[[end_priming::incomingBuffer::elements,u]]))
                                                 or TimedOut({begin_priming},6.0,u)
                                                 or (hw_detected_failure@u and (exists v~Item that
                                                       v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                           or
                                                           (stop_pumping_completely@u
                                                           and (exists v~Item that
                                                                 v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (pump_at_KVO_rate@u
                                                                     and (exists v~Item that
                                                                           v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                                               >>
S [1306] accept AadlEvent via hw_detected_failure
Q [1307] << PRIME_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Priming_hw_detected_failure.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Priming_hw_detected_failure.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_halt_Priming_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Priming_hw_detected_failure
By: reduce succession
P [1307] << PRIME_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
S [1309] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1310] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Priming_hw_detected_failure.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Priming_hw_detected_failure.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_halt_Priming_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Priming_hw_detected_failure
By: reduce succession
P [1310] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1312] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1313] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Priming_hw_detected_failure.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Priming_hw_detected_failure.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_halt_Priming_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Priming_hw_detected_failure
By: reduce succession
P [1313] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1314] send infusion_flow_rate.itm via infusion_flow_rate
Q [1315] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Priming_hw_detected_failure.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Priming_hw_detected_failure.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_halt_Priming_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Priming_hw_detected_failure
By: reduce succession
P [1315] << HALT() and PB_DURATION_A() >>
S [1316] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1317] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Priming_hw_detected_failure.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Priming_hw_detected_failure.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_halt_Priming_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Priming_hw_detected_failure
By: reduce succession
P [1317] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1318] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Priming_hw_detected_failure.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_Priming_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely
By: reduce succession
P [525] << (PRIME_RATE() and PB_DURATION_A())
           and (stop_pumping_completely@now and (exists v~Item that
                 v in I[[stop_pumping_completely::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(Priming) ., now are
                  not ((end_priming@u and (exists v~Item that
                                             v in I[[end_priming::incomingBuffer::elements,u]]))
                                                 or TimedOut({begin_priming},6.0,u)
                                                 or (hw_detected_failure@u and (exists v~Item that
                                                       v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                           or
                                                           (stop_pumping_completely@u
                                                           and (exists v~Item that
                                                                 v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (pump_at_KVO_rate@u
                                                                     and (exists v~Item that
                                                                           v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                                               >>
S [1328] accept AadlEvent via stop_pumping_completely
Q [1329] << PRIME_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_halt_Priming_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely
By: reduce succession
P [1329] << PRIME_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
S [1331] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1332] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_halt_Priming_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely
By: reduce succession
P [1332] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1334] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1335] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_halt_Priming_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely
By: reduce succession
P [1335] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1336] send infusion_flow_rate.itm via infusion_flow_rate
Q [1337] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_halt_Priming_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely
By: reduce succession
P [1337] << HALT() and PB_DURATION_A() >>
S [1338] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1339] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_halt_Priming_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely
By: reduce succession
P [1339] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1340] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_PumpKVORate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure
By: reduce succession
P [541] << (KVO_RATE() and PB_DURATION_A())
           and (hw_detected_failure@now and (exists v~Item that
                                               v in
                                            I[[hw_detected_failure::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpKVORate) ., now are
                  not ((halt_infusion@u and (exists v~Item that
                                               v in I[[halt_infusion::incomingBuffer::elements,u]]))
                                                   or (hw_detected_failure@u and (exists v~Item that
                                                         v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                             or
                                                             (stop_pumping_completely@u
                                                             and (exists v~Item that
                                                                   v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                       >>
S [1350] accept AadlEvent via hw_detected_failure
Q [1351] << KVO_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_halt_PumpKVORate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure
By: reduce succession
P [1351] << KVO_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
S [1353] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1354] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_halt_PumpKVORate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure
By: reduce succession
P [1354] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1356] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1357] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_halt_PumpKVORate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure
By: reduce succession
P [1357] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1358] send infusion_flow_rate.itm via infusion_flow_rate
Q [1359] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_halt_PumpKVORate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure
By: reduce succession
P [1359] << HALT() and PB_DURATION_A() >>
S [1360] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1361] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_halt_PumpKVORate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure
By: reduce succession
P [1361] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1362] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_PumpKVORate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely
By: reduce succession
P [541] << (KVO_RATE() and PB_DURATION_A())
           and (stop_pumping_completely@now and (exists v~Item that
                 v in I[[stop_pumping_completely::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpKVORate) ., now are
                  not ((halt_infusion@u and (exists v~Item that
                                               v in I[[halt_infusion::incomingBuffer::elements,u]]))
                                                   or (hw_detected_failure@u and (exists v~Item that
                                                         v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                             or
                                                             (stop_pumping_completely@u
                                                             and (exists v~Item that
                                                                   v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                       >>
S [1372] accept AadlEvent via stop_pumping_completely
Q [1373] << KVO_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_halt_PumpKVORate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely
By: reduce succession
P [1373] << KVO_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
S [1375] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1376] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_halt_PumpKVORate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely
By: reduce succession
P [1376] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1378] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1379] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_halt_PumpKVORate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely
By: reduce succession
P [1379] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1380] send infusion_flow_rate.itm via infusion_flow_rate
Q [1381] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_halt_PumpKVORate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely
By: reduce succession
P [1381] << HALT() and PB_DURATION_A() >>
S [1382] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1383] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_halt_PumpKVORate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely
By: reduce succession
P [1383] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1384] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_WaitForStart.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_kvo_WaitForStart

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_WaitForStart
By: reduce succession
P [527] << (HALT() and PB_DURATION_A())
           and (pump_at_KVO_rate@now and (exists v~Item that
                                            v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(WaitForStart) ., now are
                  not ((begin_priming@u and (exists v~Item that
                                               v in I[[begin_priming::incomingBuffer::elements,u]]))
                                                   or (begin_infusion@u and (exists v~Item that
                                                         v in
                                                   I[[begin_infusion::incomingBuffer::elements,u]]))
                                                             or
                                                             (hw_detected_failure@u
                                                             and (exists v~Item that
                                                                   v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                                       or
                                                                       (stop_pumping_completely@u
                                                                       and (exists v~Item that
                                                                             v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                                 or
                                                                                 (pump_at_KVO_rate@u
                                                                                 and
                                                                                 (exists v~Item that
                                                                                       v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                                           or
                                                                                   (begin_flushing@u
                                                                                           and
                                                                                           (exists
                                                                                           v~Item
                                                                                           that
                                                                                                 v in
                                                 I[[begin_flushing::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1394] accept AadlEvent via pump_at_KVO_rate
Q [1395] << HALT() and PB_DURATION_A() and pump_at_KVO_rate@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_WaitForStart.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_WaitForStart.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_kvo_WaitForStart

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_WaitForStart
By: reduce succession
P [1395] << HALT() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1397] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1398] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_WaitForStart.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_WaitForStart.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_kvo_WaitForStart

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_WaitForStart
By: reduce succession
P [1398] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1400] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1401] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_WaitForStart.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_WaitForStart.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_kvo_WaitForStart

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_WaitForStart
By: reduce succession
P [1401] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1402] send infusion_flow_rate.itm via infusion_flow_rate
Q [1403] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_WaitForStart.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_WaitForStart.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_kvo_WaitForStart

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_WaitForStart
By: reduce succession
P [1403] << HALT() and PB_DURATION_A() >>
S [1404] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1405] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_WaitForStart.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_WaitForStart.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_kvo_WaitForStart

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_WaitForStart
By: reduce succession
P [1405] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1406] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_WaitForStart.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_Priming.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_kvo_Priming

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_Priming
By: reduce succession
P [525] << (PRIME_RATE() and PB_DURATION_A())
           and (pump_at_KVO_rate@now and (exists v~Item that
                                            v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(Priming) ., now are
                  not ((end_priming@u and (exists v~Item that
                                             v in I[[end_priming::incomingBuffer::elements,u]]))
                                                 or TimedOut({begin_priming},6.0,u)
                                                 or (hw_detected_failure@u and (exists v~Item that
                                                       v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                           or
                                                           (stop_pumping_completely@u
                                                           and (exists v~Item that
                                                                 v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (pump_at_KVO_rate@u
                                                                     and (exists v~Item that
                                                                           v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                                               >>
S [1416] accept AadlEvent via pump_at_KVO_rate
Q [1417] << PRIME_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_Priming.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_Priming.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_kvo_Priming

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_Priming
By: reduce succession
P [1417] << PRIME_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1419] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1420] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_Priming.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_Priming.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_kvo_Priming

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_Priming
By: reduce succession
P [1420] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1422] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1423] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_Priming.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_Priming.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_kvo_Priming

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_Priming
By: reduce succession
P [1423] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1424] send infusion_flow_rate.itm via infusion_flow_rate
Q [1425] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_Priming.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_Priming.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_kvo_Priming

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_Priming
By: reduce succession
P [1425] << HALT() and PB_DURATION_A() >>
S [1426] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1427] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_Priming.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_Priming.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_kvo_Priming

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_Priming
By: reduce succession
P [1427] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1428] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_Priming.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpBasalRate.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for network_kvo_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpBasalRate
By: reduce succession
P [529] << (BASAL_RATE_A() and PB_DURATION_A())
           and (network_KVO_rate@now and (exists v~Item that
                                            v in
                                               I[[network_KVO_rate::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpBasalRate) ., now are
                  not ((patient_request_not_too_soon@u and (exists v~Item that
                        v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                            or (cp_bolus_duration@u and (exists v~Item that
                                  v in I[[cp_bolus_duration::incomingBuffer::elements,u]]))
                                      or (cp_clinician_request_bolus@u and (exists v~Item that
                                            v in
                                       I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))
                                                or (hw_detected_failure@u and (exists v~Item that
                                                      v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                          or
                                                          (stop_pumping_completely@u
                                                          and (exists v~Item that
                                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (pump_at_KVO_rate@u
                                                                    and (exists v~Item that
                                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                              or
                                                                              (halt_infusion@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                                        or
                                                                                 (network_KVO_rate@u
                                                                                        and
                                                                                        (exists
                                                                                        v~Item that
                                                                                              v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1438] accept AadlEvent via network_KVO_rate
Q [1439] << BASAL_RATE_A() and PB_DURATION_A() and network_KVO_rate@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_PumpBasalRate.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpBasalRate.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for network_kvo_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpBasalRate
By: reduce succession
P [1439] << BASAL_RATE_A() and PB_DURATION_A() and network_KVO_rate@now >>
S [1441] assign la := iPCA_Types::LastAction::KVOcommand
Q [1442] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_PumpBasalRate.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpBasalRate.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for network_kvo_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpBasalRate
By: reduce succession
P [1442] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
S [1444] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1445] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_PumpBasalRate.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpBasalRate.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for network_kvo_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpBasalRate
By: reduce succession
P [1445] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1446] send infusion_flow_rate.itm via infusion_flow_rate
Q [1447] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_PumpBasalRate.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpBasalRate.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for network_kvo_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpBasalRate
By: reduce succession
P [1447] << KVO_RATE() and PB_DURATION_A() >>
S [1448] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1449] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_PumpBasalRate.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpBasalRate.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for network_kvo_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpBasalRate
By: reduce succession
P [1449] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1450] send Pumping_Mode.itm via Pumping_Mode
Q [543] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_PumpBasalRate.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpPatientButtonVTBI.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for network_kvo_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpPatientButtonVTBI
By: reduce succession
P [531] << (PB_RATE() and PB_DURATION_A())
           and (network_KVO_rate@now and (exists v~Item that
                                            v in
                                               I[[network_KVO_rate::incomingBuffer::elements,now]]))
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                    or (halt_infusion@u and (exists v~Item that
                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                              or
                                                              (network_KVO_rate@u
                                                              and (exists v~Item that
                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                        >>
S [1460] accept AadlEvent via network_KVO_rate
Q [1461] << PB_RATE() and PB_DURATION_A() and network_KVO_rate@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_PumpPatientButtonVTBI.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpPatientButtonVTBI.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for network_kvo_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpPatientButtonVTBI
By: reduce succession
P [1461] << PB_RATE() and PB_DURATION_A() and network_KVO_rate@now >>
S [1463] assign la := iPCA_Types::LastAction::KVOcommand
Q [1464] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_PumpPatientButtonVTBI.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpPatientButtonVTBI.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for network_kvo_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpPatientButtonVTBI
By: reduce succession
P [1464] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
S [1466] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1467] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_PumpPatientButtonVTBI.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpPatientButtonVTBI.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for network_kvo_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpPatientButtonVTBI
By: reduce succession
P [1467] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1468] send infusion_flow_rate.itm via infusion_flow_rate
Q [1469] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_PumpPatientButtonVTBI.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpPatientButtonVTBI.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for network_kvo_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpPatientButtonVTBI
By: reduce succession
P [1469] << KVO_RATE() and PB_DURATION_A() >>
S [1470] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1471] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_PumpPatientButtonVTBI.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpPatientButtonVTBI.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for network_kvo_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpPatientButtonVTBI
By: reduce succession
P [1471] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1472] send Pumping_Mode.itm via Pumping_Mode
Q [543] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_PumpPatientButtonVTBI.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpCCBRate.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for network_kvo_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpCCBRate
By: reduce succession
P [535] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
           and (network_KVO_rate@now and (exists v~Item that
                                            v in
                                               I[[network_KVO_rate::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpCCBRate) ., now are
                  not (ElapsedSince(PumpCCBRate,realOf(I[[Rate_Controller::square_remaining,u]]),u)
                      or (patient_request_not_too_soon@u and (exists v~Item that
                            v in I[[patient_request_not_too_soon::incomingBuffer::elements,u]]))
                                or (hw_detected_failure@u and (exists v~Item that
                                      v in I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                          or (stop_pumping_completely@u and (exists v~Item that
                                                v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                    or (pump_at_KVO_rate@u and (exists v~Item that
                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                              or
                                                              (halt_infusion@u
                                                              and (exists v~Item that
                                                                    v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                        or
                                                                        (network_KVO_rate@u
                                                                        and (exists v~Item that
                                                                              v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                  >>
S [1482] accept AadlEvent via network_KVO_rate
Q [1483] << CCB_RATE() and PB_DURATION_A() and network_KVO_rate@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_PumpCCBRate.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpCCBRate.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for network_kvo_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpCCBRate
By: reduce succession
P [1483] << CCB_RATE() and PB_DURATION_A() and network_KVO_rate@now >>
S [1485] assign la := iPCA_Types::LastAction::KVOcommand
Q [1486] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_PumpCCBRate.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpCCBRate.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for network_kvo_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpCCBRate
By: reduce succession
P [1486] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
S [1488] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1489] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_PumpCCBRate.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpCCBRate.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for network_kvo_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpCCBRate
By: reduce succession
P [1489] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1490] send infusion_flow_rate.itm via infusion_flow_rate
Q [1491] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_PumpCCBRate.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpCCBRate.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for network_kvo_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpCCBRate
By: reduce succession
P [1491] << KVO_RATE() and PB_DURATION_A() >>
S [1492] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1493] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_PumpCCBRate.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpCCBRate.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for network_kvo_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpCCBRate
By: reduce succession
P [1493] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1494] send Pumping_Mode.itm via Pumping_Mode
Q [543] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_PumpCCBRate.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_ButtonDuringSquare.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for network_kvo_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_ButtonDuringSquare
By: reduce succession
P [538] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
           and (network_KVO_rate@now and (exists v~Item that
                                            v in
                                               I[[network_KVO_rate::incomingBuffer::elements,now]]))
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                    or (halt_infusion@u and (exists v~Item that
                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                              or
                                                              (network_KVO_rate@u
                                                              and (exists v~Item that
                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                        >>
S [1504] accept AadlEvent via network_KVO_rate
Q [1505] << PB_RATE() and PB_DURATION_A() and network_KVO_rate@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_ButtonDuringSquare.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_ButtonDuringSquare.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for network_kvo_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_ButtonDuringSquare
By: reduce succession
P [1505] << PB_RATE() and PB_DURATION_A() and network_KVO_rate@now >>
S [1507] assign la := iPCA_Types::LastAction::KVOcommand
Q [1508] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_ButtonDuringSquare.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_ButtonDuringSquare.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for network_kvo_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_ButtonDuringSquare
By: reduce succession
P [1508] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
S [1510] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1511] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_ButtonDuringSquare.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_ButtonDuringSquare.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for network_kvo_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_ButtonDuringSquare
By: reduce succession
P [1511] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1512] send infusion_flow_rate.itm via infusion_flow_rate
Q [1513] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_ButtonDuringSquare.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_ButtonDuringSquare.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for network_kvo_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_ButtonDuringSquare
By: reduce succession
P [1513] << KVO_RATE() and PB_DURATION_A() >>
S [1514] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1515] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_ButtonDuringSquare.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_ButtonDuringSquare.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for network_kvo_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_ButtonDuringSquare
By: reduce succession
P [1515] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1516] send Pumping_Mode.itm via Pumping_Mode
Q [543] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::network_kvo_ButtonDuringSquare.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::resume_network_kvo.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for resume_network_kvo

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::resume_network_kvo
By: reduce succession
P [543] << (KVO_RATE() and PB_DURATION_A())
           and (begin_infusion@now and (exists v~Item that
                                          v in I[[begin_infusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpNetworkKVORate) ., now are
                  not ((begin_infusion@u and (exists v~Item that
                                                v in
                                                   I[[begin_infusion::incomingBuffer::elements,u]]))
                                                    or (pump_at_KVO_rate@u and (exists v~Item that
                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                              or
                                                              (hw_detected_failure@u
                                                              and (exists v~Item that
                                                                    v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                                        or
                                                                        (stop_pumping_completely@u
                                                                        and (exists v~Item that
                                                                              v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                                  or
                                                                                  (halt_infusion@u
                                                                                  and
                                                                                  (exists v~Item
                                                                                  that
                                                                                        v in
                                                  I[[halt_infusion::incomingBuffer::elements,u]]))))
                                                                                            >>
S [1526] accept AadlEvent via begin_infusion
Q [1527] << KVO_RATE() and PB_DURATION_A() and begin_infusion@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::resume_network_kvo.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::resume_network_kvo.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for resume_network_kvo

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::resume_network_kvo
By: reduce succession
P [1527] << KVO_RATE() and PB_DURATION_A() and begin_infusion@now >>
S [1528] assign la := iPCA_Types::LastAction::StartButton
Q [1529] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY()
                and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::resume_network_kvo.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::resume_network_kvo.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for resume_network_kvo

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::resume_network_kvo
By: reduce succession
P [1529] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY()
                and PB_DURATION_A() >>
S [1531] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [1532] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::resume_network_kvo.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::resume_network_kvo.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for resume_network_kvo

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::resume_network_kvo
By: reduce succession
P [1532] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
S [1533] send infusion_flow_rate.itm via infusion_flow_rate
Q [1534] << BASAL_RATE_A() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::resume_network_kvo.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::resume_network_kvo.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for resume_network_kvo

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::resume_network_kvo
By: reduce succession
P [1534] << BASAL_RATE_A() and PB_DURATION_A() >>
S [1535] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal
Q [1536] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::resume_network_kvo.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::resume_network_kvo.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for resume_network_kvo

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::resume_network_kvo
By: reduce succession
P [1536] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
S [1537] send Pumping_Mode.itm via Pumping_Mode
Q [529] << BASAL_RATE_A() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::resume_network_kvo.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpNetworkKVORate.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_kvo_PumpNetworkKVORate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpNetworkKVORate
By: reduce succession
P [543] << (KVO_RATE() and PB_DURATION_A())
           and (pump_at_KVO_rate@now and (exists v~Item that
                                            v in
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpNetworkKVORate) ., now are
                  not ((begin_infusion@u and (exists v~Item that
                                                v in
                                                   I[[begin_infusion::incomingBuffer::elements,u]]))
                                                    or (pump_at_KVO_rate@u and (exists v~Item that
                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                              or
                                                              (hw_detected_failure@u
                                                              and (exists v~Item that
                                                                    v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                                        or
                                                                        (stop_pumping_completely@u
                                                                        and (exists v~Item that
                                                                              v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                                  or
                                                                                  (halt_infusion@u
                                                                                  and
                                                                                  (exists v~Item
                                                                                  that
                                                                                        v in
                                                  I[[halt_infusion::incomingBuffer::elements,u]]))))
                                                                                            >>
S [1547] accept AadlEvent via pump_at_KVO_rate
Q [1548] << KVO_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpNetworkKVORate.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpNetworkKVORate.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_kvo_PumpNetworkKVORate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpNetworkKVORate
By: reduce succession
P [1548] << KVO_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1550] assign la := iPCA_Types::LastAction::KVOalarm
Q [1551] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpNetworkKVORate.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpNetworkKVORate.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_kvo_PumpNetworkKVORate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpNetworkKVORate
By: reduce succession
P [1551] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
S [1553] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1554] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpNetworkKVORate.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpNetworkKVORate.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_kvo_PumpNetworkKVORate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpNetworkKVORate
By: reduce succession
P [1554] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1555] send infusion_flow_rate.itm via infusion_flow_rate
Q [1556] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpNetworkKVORate.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpNetworkKVORate.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_kvo_PumpNetworkKVORate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpNetworkKVORate
By: reduce succession
P [1556] << KVO_RATE() and PB_DURATION_A() >>
S [1557] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1558] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpNetworkKVORate.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpNetworkKVORate.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_kvo_PumpNetworkKVORate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpNetworkKVORate
By: reduce succession
P [1558] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1559] send Pumping_Mode.itm via Pumping_Mode
Q [541] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpNetworkKVORate.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_PumpNetworkKVORate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure
By: reduce succession
P [543] << (KVO_RATE() and PB_DURATION_A())
           and (hw_detected_failure@now and (exists v~Item that
                                               v in
                                            I[[hw_detected_failure::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpNetworkKVORate) ., now are
                  not ((begin_infusion@u and (exists v~Item that
                                                v in
                                                   I[[begin_infusion::incomingBuffer::elements,u]]))
                                                    or (pump_at_KVO_rate@u and (exists v~Item that
                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                              or
                                                              (hw_detected_failure@u
                                                              and (exists v~Item that
                                                                    v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                                        or
                                                                        (stop_pumping_completely@u
                                                                        and (exists v~Item that
                                                                              v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                                  or
                                                                                  (halt_infusion@u
                                                                                  and
                                                                                  (exists v~Item
                                                                                  that
                                                                                        v in
                                                  I[[halt_infusion::incomingBuffer::elements,u]]))))
                                                                                            >>
S [1569] accept AadlEvent via hw_detected_failure
Q [1570] << KVO_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_halt_PumpNetworkKVORate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure
By: reduce succession
P [1570] << KVO_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
S [1572] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1573] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_halt_PumpNetworkKVORate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure
By: reduce succession
P [1573] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1575] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1576] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_halt_PumpNetworkKVORate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure
By: reduce succession
P [1576] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1577] send infusion_flow_rate.itm via infusion_flow_rate
Q [1578] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_halt_PumpNetworkKVORate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure
By: reduce succession
P [1578] << HALT() and PB_DURATION_A() >>
S [1579] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1580] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_halt_PumpNetworkKVORate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure
By: reduce succession
P [1580] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1581] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_PumpNetworkKVORate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely
By: reduce succession
P [543] << (KVO_RATE() and PB_DURATION_A())
           and (stop_pumping_completely@now and (exists v~Item that
                 v in I[[stop_pumping_completely::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpNetworkKVORate) ., now are
                  not ((begin_infusion@u and (exists v~Item that
                                                v in
                                                   I[[begin_infusion::incomingBuffer::elements,u]]))
                                                    or (pump_at_KVO_rate@u and (exists v~Item that
                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                              or
                                                              (hw_detected_failure@u
                                                              and (exists v~Item that
                                                                    v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                                        or
                                                                        (stop_pumping_completely@u
                                                                        and (exists v~Item that
                                                                              v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                                  or
                                                                                  (halt_infusion@u
                                                                                  and
                                                                                  (exists v~Item
                                                                                  that
                                                                                        v in
                                                  I[[halt_infusion::incomingBuffer::elements,u]]))))
                                                                                            >>
S [1591] accept AadlEvent via stop_pumping_completely
Q [1592] << KVO_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_halt_PumpNetworkKVORate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely
By: reduce succession
P [1592] << KVO_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
S [1594] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1595] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_halt_PumpNetworkKVORate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely
By: reduce succession
P [1595] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1597] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1598] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_halt_PumpNetworkKVORate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely
By: reduce succession
P [1598] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1599] send infusion_flow_rate.itm via infusion_flow_rate
Q [1600] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_halt_PumpNetworkKVORate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely
By: reduce succession
P [1600] << HALT() and PB_DURATION_A() >>
S [1601] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1602] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_halt_PumpNetworkKVORate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely
By: reduce succession
P [1602] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1603] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpNetworkKVORate.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for stop_PumpNetworkKVORate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpNetworkKVORate
By: reduce succession
P [543] << (KVO_RATE() and PB_DURATION_A())
           and (halt_infusion@now and (exists v~Item that
                                         v in I[[halt_infusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpNetworkKVORate) ., now are
                  not ((begin_infusion@u and (exists v~Item that
                                                v in
                                                   I[[begin_infusion::incomingBuffer::elements,u]]))
                                                    or (pump_at_KVO_rate@u and (exists v~Item that
                                                          v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                              or
                                                              (hw_detected_failure@u
                                                              and (exists v~Item that
                                                                    v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                                        or
                                                                        (stop_pumping_completely@u
                                                                        and (exists v~Item that
                                                                              v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                                  or
                                                                                  (halt_infusion@u
                                                                                  and
                                                                                  (exists v~Item
                                                                                  that
                                                                                        v in
                                                  I[[halt_infusion::incomingBuffer::elements,u]]))))
                                                                                            >>
S [1613] accept AadlEvent via halt_infusion
Q [1614] << KVO_RATE() and PB_DURATION_A() and halt_infusion@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpNetworkKVORate.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpNetworkKVORate.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for stop_PumpNetworkKVORate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpNetworkKVORate
By: reduce succession
P [1614] << KVO_RATE() and PB_DURATION_A() and halt_infusion@now >>
S [1616] assign la := iPCA_Types::LastAction::StopButton
Q [1617] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpNetworkKVORate.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpNetworkKVORate.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for stop_PumpNetworkKVORate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpNetworkKVORate
By: reduce succession
P [1617] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
S [1619] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1620] << HALT() and PB_DURATION_A() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpNetworkKVORate.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpNetworkKVORate.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for stop_PumpNetworkKVORate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpNetworkKVORate
By: reduce succession
P [1620] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1621] send infusion_flow_rate.itm via infusion_flow_rate
Q [1622] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpNetworkKVORate.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpNetworkKVORate.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for stop_PumpNetworkKVORate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpNetworkKVORate
By: reduce succession
P [1622] << HALT() and PB_DURATION_A() >>
S [1623] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1624] << HALT() and PB_DURATION_A() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpNetworkKVORate.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpNetworkKVORate.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for stop_PumpNetworkKVORate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::stop_PumpNetworkKVORate
By: reduce succession
P [1624] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1625] send Pumping_Mode.itm via Pumping_Mode
Q [527] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpNetworkKVORate.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::flush_WaitForStart.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for flush_WaitForStart

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::flush_WaitForStart
By: reduce succession
P [527] << (HALT() and PB_DURATION_A())
           and (begin_flushing@now and (exists v~Item that
                                          v in I[[begin_flushing::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(WaitForStart) ., now are
                  not ((begin_priming@u and (exists v~Item that
                                               v in I[[begin_priming::incomingBuffer::elements,u]]))
                                                   or (begin_infusion@u and (exists v~Item that
                                                         v in
                                                   I[[begin_infusion::incomingBuffer::elements,u]]))
                                                             or
                                                             (hw_detected_failure@u
                                                             and (exists v~Item that
                                                                   v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                                       or
                                                                       (stop_pumping_completely@u
                                                                       and (exists v~Item that
                                                                             v in
                                          I[[stop_pumping_completely::incomingBuffer::elements,u]]))
                                                                                 or
                                                                                 (pump_at_KVO_rate@u
                                                                                 and
                                                                                 (exists v~Item that
                                                                                       v in
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                                           or
                                                                                   (begin_flushing@u
                                                                                           and
                                                                                           (exists
                                                                                           v~Item
                                                                                           that
                                                                                                 v in
                                                 I[[begin_flushing::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1635] accept AadlEvent via begin_flushing
Q [1636] << HALT() and begin_flushing@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::flush_WaitForStart.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::flush_WaitForStart.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for flush_WaitForStart

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::flush_WaitForStart
By: reduce succession
P [1636] << HALT() and begin_flushing@now >>
S [1637] assign la := iPCA_Types::LastAction::StartPriming
Q [1638] << begin_flushing@now and I[[Rate_Controller::la,now]] = LastAction::StartPriming >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::flush_WaitForStart.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::flush_WaitForStart.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for flush_WaitForStart

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::flush_WaitForStart
By: reduce succession
P [1638] << begin_flushing@now and I[[Rate_Controller::la,now]] = LastAction::StartPriming >>
S [1640] assign infusion_flow_rate.itm.value := iPCA_Properties::Prime_Rate
Q [1641] << PRIME_RATE() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::flush_WaitForStart.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::flush_WaitForStart.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for flush_WaitForStart

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::flush_WaitForStart
By: reduce succession
P [1641] << PRIME_RATE() and RATE_OUT() >>
S [1642] send infusion_flow_rate.itm via infusion_flow_rate
Q [1643] << PRIME_RATE() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::flush_WaitForStart.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::flush_WaitForStart.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for flush_WaitForStart

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::flush_WaitForStart
By: reduce succession
P [1643] << PRIME_RATE() >>
S [1644] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming
Q [1645] << PRIME_RATE() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::flush_WaitForStart.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::flush_WaitForStart.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for flush_WaitForStart

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::flush_WaitForStart
By: reduce succession
P [1645] << PRIME_RATE() and MODE_OUT() >>
S [1646] send Pumping_Mode.itm via Pumping_Mode
Q [547] << PRIME_RATE() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::flush_WaitForStart.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::flush_PumpingSuspended.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for flush_PumpingSuspended

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::flush_PumpingSuspended
By: reduce succession
P [545] << HALT()
           and (begin_flushing@now and (exists v~Item that
                                          v in I[[begin_flushing::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpingSuspended) ., now are
                  not (begin_flushing@u and (exists v~Item that
                                               v in
                                                  I[[begin_flushing::incomingBuffer::elements,u]])))
                                                   >>
S [1656] accept AadlEvent via begin_flushing
Q [1657] << HALT() and begin_flushing@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::flush_PumpingSuspended.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::flush_PumpingSuspended.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for flush_PumpingSuspended

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::flush_PumpingSuspended
By: reduce succession
P [1657] << HALT() and begin_flushing@now >>
S [1658] assign la := iPCA_Types::LastAction::StartPriming
Q [1659] << begin_flushing@now and I[[Rate_Controller::la,now]] = LastAction::StartPriming >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::flush_PumpingSuspended.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::flush_PumpingSuspended.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for flush_PumpingSuspended

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::flush_PumpingSuspended
By: reduce succession
P [1659] << begin_flushing@now and I[[Rate_Controller::la,now]] = LastAction::StartPriming >>
S [1661] assign infusion_flow_rate.itm.value := iPCA_Properties::Prime_Rate
Q [1662] << PRIME_RATE() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::flush_PumpingSuspended.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::flush_PumpingSuspended.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for flush_PumpingSuspended

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::flush_PumpingSuspended
By: reduce succession
P [1662] << PRIME_RATE() and RATE_OUT() >>
S [1663] send infusion_flow_rate.itm via infusion_flow_rate
Q [1664] << PRIME_RATE() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::flush_PumpingSuspended.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::flush_PumpingSuspended.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for flush_PumpingSuspended

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::flush_PumpingSuspended
By: reduce succession
P [1664] << PRIME_RATE() >>
S [1665] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming
Q [1666] << PRIME_RATE() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::flush_PumpingSuspended.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::flush_PumpingSuspended.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for flush_PumpingSuspended

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::flush_PumpingSuspended
By: reduce succession
P [1666] << PRIME_RATE() and MODE_OUT() >>
S [1667] send Pumping_Mode.itm via Pumping_Mode
Q [547] << PRIME_RATE() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::flush_PumpingSuspended.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::end_flush.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for end_flush

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::end_flush
By: reduce succession
P [547] << PRIME_RATE()
           and (end_flushing@now and (exists v~Item that
                                        v in I[[end_flushing::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(Flushing) ., now are
                  not ((end_flushing@u and (exists v~Item that
                                              v in I[[end_flushing::incomingBuffer::elements,u]]))
                                                  or (hw_detected_failure@u and (exists v~Item that
                                                        v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                            or
                                                            (stop_pumping_completely@u
                                                            and (exists v~Item that
                                                                  v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                      >>
S [1677] accept AadlEvent via end_flushing
Q [1678] << PRIME_RATE() and end_flushing@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::end_flush.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::end_flush.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for end_flush

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::end_flush
By: reduce succession
P [1678] << PRIME_RATE() and end_flushing@now >>
S [1679] assign la := iPCA_Types::LastAction::EndPriming
Q [1680] << I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::end_flush.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::end_flush.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for end_flush

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::end_flush
By: reduce succession
P [1680] << I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
S [1681] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1682] << HALT() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::end_flush.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::end_flush.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for end_flush

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::end_flush
By: reduce succession
P [1682] << HALT() and RATE_OUT() >>
S [1683] send infusion_flow_rate.itm via infusion_flow_rate
Q [1684] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::end_flush.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::end_flush.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for end_flush

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::end_flush
By: reduce succession
P [1684] << HALT() >>
S [1685] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1686] << HALT() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::end_flush.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::end_flush.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for end_flush

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::end_flush
By: reduce succession
P [1686] << HALT() and MODE_OUT() >>
S [1687] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::end_flush.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_Flushing_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure
By: reduce succession
P [547] << PRIME_RATE()
           and (hw_detected_failure@now and (exists v~Item that
                                               v in
                                            I[[hw_detected_failure::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(Flushing) ., now are
                  not ((end_flushing@u and (exists v~Item that
                                              v in I[[end_flushing::incomingBuffer::elements,u]]))
                                                  or (hw_detected_failure@u and (exists v~Item that
                                                        v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                            or
                                                            (stop_pumping_completely@u
                                                            and (exists v~Item that
                                                                  v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                      >>
S [1697] accept AadlEvent via hw_detected_failure
Q [1698] << PRIME_RATE() and hw_detected_failure@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_halt_Flushing_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure
By: reduce succession
P [1698] << PRIME_RATE() and hw_detected_failure@now >>
S [1699] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1700] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_halt_Flushing_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure
By: reduce succession
P [1700] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump >>
S [1701] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1702] << HALT() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_halt_Flushing_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure
By: reduce succession
P [1702] << HALT() and RATE_OUT() >>
S [1703] send infusion_flow_rate.itm via infusion_flow_rate
Q [1704] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_halt_Flushing_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure
By: reduce succession
P [1704] << HALT() >>
S [1705] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1706] << HALT() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_halt_Flushing_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure
By: reduce succession
P [1706] << HALT() and MODE_OUT() >>
S [1707] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_Flushing_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely
By: reduce succession
P [547] << PRIME_RATE()
           and (stop_pumping_completely@now and (exists v~Item that
                 v in I[[stop_pumping_completely::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(Flushing) ., now are
                  not ((end_flushing@u and (exists v~Item that
                                              v in I[[end_flushing::incomingBuffer::elements,u]]))
                                                  or (hw_detected_failure@u and (exists v~Item that
                                                        v in
                                              I[[hw_detected_failure::incomingBuffer::elements,u]]))
                                                            or
                                                            (stop_pumping_completely@u
                                                            and (exists v~Item that
                                                                  v in
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                      >>
S [1717] accept AadlEvent via stop_pumping_completely
Q [1718] << PRIME_RATE() and stop_pumping_completely@now >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely.2

Rate_Controller.i: <<Q1>> S2 <<Q2>> in sequential composition for alarm_halt_Flushing_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely
By: reduce succession
P [1718] << PRIME_RATE() and stop_pumping_completely@now >>
S [1719] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1720] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely.3

Rate_Controller.i: <<Q2>> S3 <<Q3>> in sequential composition for alarm_halt_Flushing_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely
By: reduce succession
P [1720] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump >>
S [1721] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1722] << HALT() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely.4

Rate_Controller.i: <<Q3>> S4 <<Q4>> in sequential composition for alarm_halt_Flushing_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely
By: reduce succession
P [1722] << HALT() and RATE_OUT() >>
S [1723] send infusion_flow_rate.itm via infusion_flow_rate
Q [1724] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely.5

Rate_Controller.i: <<Q4>> S5 <<Q5>> in sequential composition for alarm_halt_Flushing_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely
By: reduce succession
P [1724] << HALT() >>
S [1725] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1726] << HALT() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for alarm_halt_Flushing_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely
By: reduce succession
P [1726] << HALT() and MODE_OUT() >>
S [1727] send Pumping_Mode.itm via Pumping_Mode
Q [545] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end PCA_1.Rate_Controller.i
