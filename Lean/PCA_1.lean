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
P [512] << RxOKAY() >>
S [511] ->
Q [558] << ((realOf(I[[patient_bolus_rate::itm::value,now]]) <= 0)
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
P [524] << BASAL_RATE_A() and PB_DURATION_A() >>
S [523] ->
Q [751] << (((realOf(I[[Rate_Controller::square_duration,now]]) <= 0.0)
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
P [547] << (begin_infusion@now and (exists v~Item that
                                      v in I[[begin_infusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(WaitForRx) ., now are
                  not (begin_infusion@u and (exists v~Item that
                                               v in
                                                  I[[begin_infusion::incomingBuffer::elements,u]])))
                                                   >>
S [552] accept AadlEvent via begin_infusion
Q [553] << begin_infusion@now >>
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
P [553] << begin_infusion@now >>
S [554] ->
Q [512] << RxOKAY() >>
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
P [512] << RxOKAY()
           and ((realOf(I[[patient_bolus_rate::itm::value,now]]) > 0)
               and (realOf(I[[square_bolus_rate::itm::value,now]]) > 0)) >>
S [570] assign pb_duration := vtbi.itm.value / patient_bolus_rate.itm.value
Q [571] << RxOKAY() and PB_DURATION_A() >>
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
P [571] << RxOKAY() and PB_DURATION_A() >>
S [572] assign square_duration := vtbi.itm.value / square_bolus_rate.itm.value
Q [573] << RxOKAY() and PB_DURATION_A() >>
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
P [514] << (RxOKAY() and PB_DURATION_A())
           and (begin_priming@now and (exists v~Item that
                                         v in I[[begin_priming::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(RxApproved) ., now are
                  not (begin_priming@u and (exists v~Item that
                                              v in I[[begin_priming::incomingBuffer::elements,u]])))
                                                  >>
S [583] accept AadlEvent via begin_priming
Q [584] << RxOKAY() and PB_DURATION_A() and begin_priming@now >>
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
P [584] << RxOKAY() and PB_DURATION_A() and begin_priming@now >>
S [585] assign la := iPCA_Types::LastAction::StartPriming
Q [586] << begin_priming@now and RxOKAY() and I[[Rate_Controller::la,now]] =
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
P [586] << begin_priming@now and RxOKAY() and I[[Rate_Controller::la,now]] =
               LastAction::StartPriming and PB_DURATION_A() >>
S [588] assign infusion_flow_rate.itm.value := iPCA_Properties::Prime_Rate
Q [589] << RxOKAY() and PB_DURATION_A() and PRIME_RATE() and RATE_OUT() >>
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
P [589] << RxOKAY() and PB_DURATION_A() and PRIME_RATE() and RATE_OUT() >>
S [590] send infusion_flow_rate.itm via infusion_flow_rate
Q [591] << RxOKAY() and PB_DURATION_A() and PRIME_RATE() >>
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
P [591] << RxOKAY() and PB_DURATION_A() and PRIME_RATE() >>
S [592] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming
Q [593] << RxOKAY() and PB_DURATION_A() and PRIME_RATE() and MODE_OUT() >>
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
P [593] << RxOKAY() and PB_DURATION_A() and PRIME_RATE() and MODE_OUT() >>
S [594] send Pumping_Mode.itm via Pumping_Mode
Q [516] << PRIME_RATE() and PB_DURATION_A() >>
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
P [516] << (PRIME_RATE() and PB_DURATION_A())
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
S [604] accept AadlEvent via end_priming
Q [605] << PRIME_RATE() and PB_DURATION_A() and end_priming@now >>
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
P [605] << PRIME_RATE() and PB_DURATION_A() and end_priming@now >>
S [607] assign la := iPCA_Types::LastAction::EndPriming
Q [608] << PB_DURATION_A() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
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
P [608] << PB_DURATION_A() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
S [610] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [611] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [611] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [612] send infusion_flow_rate.itm via infusion_flow_rate
Q [613] << HALT() and PB_DURATION_A() >>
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
P [613] << HALT() and PB_DURATION_A() >>
S [614] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [615] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [615] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [616] send Pumping_Mode.itm via Pumping_Mode
Q [518] << HALT() and PB_DURATION_A() >>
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
P [516] << (PRIME_RATE() and PB_DURATION_A())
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
S [626] assign la := iPCA_Types::LastAction::EndPriming
Q [627] << PB_DURATION_A() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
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
P [627] << PB_DURATION_A() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
S [629] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [630] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [630] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [631] send infusion_flow_rate.itm via infusion_flow_rate
Q [632] << HALT() and PB_DURATION_A() >>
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
P [632] << HALT() and PB_DURATION_A() >>
S [633] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [634] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [634] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [635] send Pumping_Mode.itm via Pumping_Mode
Q [518] << HALT() and PB_DURATION_A() >>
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
P [518] << (HALT() and PB_DURATION_A())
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
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                           >>
S [645] accept AadlEvent via begin_priming
Q [646] << HALT() and PB_DURATION_A() and begin_priming@now >>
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
P [646] << HALT() and PB_DURATION_A() and begin_priming@now >>
S [647] assign la := iPCA_Types::LastAction::StartPriming
Q [648] << begin_priming@now and PB_DURATION_A() and I[[Rate_Controller::la,now]] =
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
P [648] << begin_priming@now and PB_DURATION_A() and I[[Rate_Controller::la,now]] =
               LastAction::StartPriming >>
S [650] assign infusion_flow_rate.itm.value := iPCA_Properties::Prime_Rate
Q [651] << PRIME_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [651] << PRIME_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [652] send infusion_flow_rate.itm via infusion_flow_rate
Q [653] << PRIME_RATE() and PB_DURATION_A() >>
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
P [653] << PRIME_RATE() and PB_DURATION_A() >>
S [654] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming
Q [655] << PRIME_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [655] << PRIME_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [656] send Pumping_Mode.itm via Pumping_Mode
Q [516] << PRIME_RATE() and PB_DURATION_A() >>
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
P [518] << (HALT() and PB_DURATION_A())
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
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                           >>
S [666] accept AadlEvent via begin_infusion
Q [667] << HALT() and PB_DURATION_A() and begin_infusion@now >>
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
P [667] << HALT() and PB_DURATION_A() and begin_infusion@now >>
S [668] assign la := iPCA_Types::LastAction::StartButton
Q [669] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY()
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
P [669] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY()
               and PB_DURATION_A() >>
S [671] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [672] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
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
P [672] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
S [673] send infusion_flow_rate.itm via infusion_flow_rate
Q [674] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [674] << BASAL_RATE_A() and PB_DURATION_A() >>
S [675] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal
Q [676] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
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
P [676] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
S [677] send Pumping_Mode.itm via Pumping_Mode
Q [520] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [520] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [687] accept AadlEvent via patient_request_not_too_soon
Q [688] << BASAL_RATE_A() and PB_DURATION_A() and patient_request_not_too_soon@now >>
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
P [688] << BASAL_RATE_A() and PB_DURATION_A() and patient_request_not_too_soon@now >>
S [690] assign la := iPCA_Types::LastAction::PatientButton
Q [691] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and PB_DURATION_A() >>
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
P [691] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and PB_DURATION_A() >>
S [693] assign infusion_flow_rate.itm.value :=
            if patient_bolus_rate.itm.value + basal_rate.itm.value - iPCA_Properties::Max_Rate <= 0.0 [SI::mL/SI::h]
            ? patient_bolus_rate.itm.value + basal_rate.itm.value else iPCA_Properties::Max_Rate
Q [696] << PB_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [696] << PB_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [697] send infusion_flow_rate.itm via infusion_flow_rate
Q [698] << PB_RATE() and PB_DURATION_A() >>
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
P [698] << PB_RATE() and PB_DURATION_A() >>
S [699] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Patient_Bolus
Q [700] << PB_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [700] << PB_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [701] send Pumping_Mode.itm via Pumping_Mode
Q [522] << PB_RATE() and PB_DURATION_A() >>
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
P [522] << (PB_RATE() and PB_DURATION_A())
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
S [711] assign la := iPCA_Types::LastAction::ResumeBasal
Q [712] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and PB_DURATION_A() >>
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
P [712] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and PB_DURATION_A() >>
S [714] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [715] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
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
P [715] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
S [716] send infusion_flow_rate.itm via infusion_flow_rate
Q [717] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [717] << BASAL_RATE_A() and PB_DURATION_A() >>
S [718] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal
Q [719] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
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
P [719] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
S [720] send Pumping_Mode.itm via Pumping_Mode
Q [520] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [520] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [730] accept AadlEvent via cp_bolus_duration
Q [731] << BASAL_RATE_A() and PB_DURATION_A() and cp_bolus_duration@now >>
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
P [731] << BASAL_RATE_A() and PB_DURATION_A() and cp_bolus_duration@now >>
S [733] assign square_duration := cp_bolus_duration.itm.value
Q [734] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [520] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [744] accept AadlEvent via cp_clinician_request_bolus
Q [745] << BASAL_RATE_A() and PB_DURATION_A() and cp_clinician_request_bolus@now >>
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
P [745] << BASAL_RATE_A() and PB_DURATION_A() and cp_clinician_request_bolus@now >>
S [747] ->
Q [524] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [524] << (BASAL_RATE_A() and PB_DURATION_A())
           and (((realOf(I[[Rate_Controller::square_duration,now]]) <= 0.0)
               or (realOf(I[[Rate_Controller::square_duration,now]]) <
               realOf(I[[minimum_time_between_bolus::itm::value,now]])))
               or (realOf(I[[Rate_Controller::square_duration,now]]) > 21600)) >>
S [758] send new AadlEvent() via bolus_refused
Q [520] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [524] << (BASAL_RATE_A() and PB_DURATION_A())
           and (((realOf(I[[Rate_Controller::square_duration,now]]) > 0.0)
               and (realOf(I[[Rate_Controller::square_duration,now]]) >=
               realOf(I[[minimum_time_between_bolus::itm::value,now]])))
               and (realOf(I[[Rate_Controller::square_duration,now]]) <= 21600)) >>
S [770] assign square_remaining := square_duration / 1 [SI::s]
Q [771] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [771] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [772] assign tla := seconds(localClock.currentTime)
Q [773] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [773] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [774] assign la := iPCA_Types::LastAction::StartSquareBolus
Q [775] << I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus and PB_DURATION_A()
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
P [775] << I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus and PB_DURATION_A()
               and BOLUS_DURATION_IN_LIMITS() >>
S [778] assign infusion_flow_rate.itm.value :=
            if vtbi.itm.value / square_duration + basal_rate.itm.value - iPCA_Properties::Max_Rate <= 0.0 [SI::mL/SI::h]
            ? vtbi.itm.value / square_duration + basal_rate.itm.value else iPCA_Properties::Max_Rate
Q [781] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>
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
P [781] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>
S [783] send infusion_flow_rate.itm via infusion_flow_rate
Q [784] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [784] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [786] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Clinician_Bolus
Q [787] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>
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
P [787] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>
S [789] send Pumping_Mode.itm via Pumping_Mode
Q [526] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [526] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [799] assign la := iPCA_Types::LastAction::ResumeBasal
Q [800] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and PB_DURATION_A() >>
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
P [800] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and PB_DURATION_A() >>
S [802] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [803] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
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
P [803] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
S [804] send infusion_flow_rate.itm via infusion_flow_rate
Q [805] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [805] << BASAL_RATE_A() and PB_DURATION_A() >>
S [806] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal
Q [807] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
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
P [807] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
S [808] send Pumping_Mode.itm via Pumping_Mode
Q [520] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [526] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [818] accept AadlEvent via patient_request_not_too_soon
Q [819] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS()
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
P [819] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS()
               and patient_request_not_too_soon@now >>
S [822] assign square_remaining :=
            (square_remaining - (seconds(localClock.currentTime) - tla)) as Domain::DurationInSeconds
Q [824] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [824] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [825] assign la := iPCA_Types::LastAction::PatientButton
Q [826] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and PB_DURATION_A()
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
P [826] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and PB_DURATION_A()
               and BOLUS_DURATION_IN_LIMITS() >>
S [829] assign infusion_flow_rate.itm.value :=
            if patient_bolus_rate.itm.value + basal_rate.itm.value - iPCA_Properties::Max_Rate <= 0.0 [SI::mL/SI::h]
            ? patient_bolus_rate.itm.value + basal_rate.itm.value else iPCA_Properties::Max_Rate
Q [832] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>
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
P [832] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>
S [834] send infusion_flow_rate.itm via infusion_flow_rate
Q [835] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [835] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [837] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Patient_Bolus
Q [838] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>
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
P [838] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>
S [840] send Pumping_Mode.itm via Pumping_Mode
Q [529] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [529] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [850] assign tla := seconds(localClock.currentTime)
Q [851] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [851] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [852] assign la := iPCA_Types::LastAction::ResumeSquareBolus
Q [853] << I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus and PB_DURATION_A()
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
P [853] << I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus and PB_DURATION_A()
               and BOLUS_DURATION_IN_LIMITS() >>
S [856] assign infusion_flow_rate.itm.value :=
            if vtbi.itm.value / square_duration + basal_rate.itm.value - iPCA_Properties::Max_Rate <= 0.0 [SI::mL/SI::h]
            ? vtbi.itm.value / square_duration + basal_rate.itm.value else iPCA_Properties::Max_Rate
Q [859] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>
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
P [859] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>
S [861] send infusion_flow_rate.itm via infusion_flow_rate
Q [862] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [862] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [864] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Clinician_Bolus
Q [865] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>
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
P [865] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>
S [867] send Pumping_Mode.itm via Pumping_Mode
Q [526] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [529] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [877] accept AadlEvent via hw_detected_failure
Q [878] << PB_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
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
P [878] << PB_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
S [880] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [881] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [881] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [883] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [884] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [884] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [885] send infusion_flow_rate.itm via infusion_flow_rate
Q [886] << HALT() and PB_DURATION_A() >>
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
P [886] << HALT() and PB_DURATION_A() >>
S [887] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [888] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [888] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [889] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [529] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [899] accept AadlEvent via stop_pumping_completely
Q [900] << PB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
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
P [900] << PB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
S [902] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [903] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [903] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [905] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [906] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [906] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [907] send infusion_flow_rate.itm via infusion_flow_rate
Q [908] << HALT() and PB_DURATION_A() >>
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
P [908] << HALT() and PB_DURATION_A() >>
S [909] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [910] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [910] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [911] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [526] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [921] accept AadlEvent via hw_detected_failure
Q [922] << CCB_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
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
P [922] << CCB_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
S [924] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [925] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [925] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [927] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [928] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [928] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [929] send infusion_flow_rate.itm via infusion_flow_rate
Q [930] << HALT() and PB_DURATION_A() >>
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
P [930] << HALT() and PB_DURATION_A() >>
S [931] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [932] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [932] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [933] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [526] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [943] accept AadlEvent via stop_pumping_completely
Q [944] << CCB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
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
P [944] << CCB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
S [946] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [947] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [947] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [949] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [950] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [950] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [951] send infusion_flow_rate.itm via infusion_flow_rate
Q [952] << HALT() and PB_DURATION_A() >>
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
P [952] << HALT() and PB_DURATION_A() >>
S [953] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [954] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [954] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [955] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [520] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [965] accept AadlEvent via hw_detected_failure
Q [966] << BASAL_RATE_A() and PB_DURATION_A() and hw_detected_failure@now >>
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
P [966] << BASAL_RATE_A() and PB_DURATION_A() and hw_detected_failure@now >>
S [968] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [969] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [969] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [971] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [972] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [972] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [973] send infusion_flow_rate.itm via infusion_flow_rate
Q [974] << HALT() and PB_DURATION_A() >>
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
P [974] << HALT() and PB_DURATION_A() >>
S [975] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [976] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [976] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [977] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [520] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [987] accept AadlEvent via stop_pumping_completely
Q [988] << BASAL_RATE_A() and PB_DURATION_A() and stop_pumping_completely@now >>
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
P [988] << BASAL_RATE_A() and PB_DURATION_A() and stop_pumping_completely@now >>
S [990] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [991] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [991] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [993] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [994] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [994] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [995] send infusion_flow_rate.itm via infusion_flow_rate
Q [996] << HALT() and PB_DURATION_A() >>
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
P [996] << HALT() and PB_DURATION_A() >>
S [997] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [998] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [998] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [999] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [522] << (PB_RATE() and PB_DURATION_A())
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
S [1009] accept AadlEvent via hw_detected_failure
Q [1010] << PB_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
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
P [1010] << PB_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
S [1012] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1013] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1013] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1015] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1016] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1016] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1017] send infusion_flow_rate.itm via infusion_flow_rate
Q [1018] << HALT() and PB_DURATION_A() >>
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
P [1018] << HALT() and PB_DURATION_A() >>
S [1019] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1020] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1020] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1021] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [522] << (PB_RATE() and PB_DURATION_A())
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
S [1031] accept AadlEvent via stop_pumping_completely
Q [1032] << PB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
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
P [1032] << PB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
S [1034] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1035] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1035] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1037] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1038] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1038] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1039] send infusion_flow_rate.itm via infusion_flow_rate
Q [1040] << HALT() and PB_DURATION_A() >>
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
P [1040] << HALT() and PB_DURATION_A() >>
S [1041] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1042] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1042] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1043] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [529] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [1053] accept AadlEvent via pump_at_KVO_rate
Q [1054] << PB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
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
P [1054] << PB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1056] assign la := iPCA_Types::LastAction::KVOalarm
Q [1057] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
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
P [1057] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
S [1059] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1060] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [1060] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1061] send infusion_flow_rate.itm via infusion_flow_rate
Q [1062] << KVO_RATE() and PB_DURATION_A() >>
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
P [1062] << KVO_RATE() and PB_DURATION_A() >>
S [1063] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1064] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [1064] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1065] send Pumping_Mode.itm via Pumping_Mode
Q [532] << KVO_RATE() and PB_DURATION_A() >>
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
P [526] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [1075] accept AadlEvent via pump_at_KVO_rate
Q [1076] << CCB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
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
P [1076] << CCB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1078] assign la := iPCA_Types::LastAction::KVOalarm
Q [1079] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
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
P [1079] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
S [1081] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1082] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [1082] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1083] send infusion_flow_rate.itm via infusion_flow_rate
Q [1084] << KVO_RATE() and PB_DURATION_A() >>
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
P [1084] << KVO_RATE() and PB_DURATION_A() >>
S [1085] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1086] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [1086] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1087] send Pumping_Mode.itm via Pumping_Mode
Q [532] << KVO_RATE() and PB_DURATION_A() >>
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
P [520] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [1097] accept AadlEvent via pump_at_KVO_rate
Q [1098] << BASAL_RATE_A() and PB_DURATION_A() and pump_at_KVO_rate@now >>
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
P [1098] << BASAL_RATE_A() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1100] assign la := iPCA_Types::LastAction::KVOalarm
Q [1101] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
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
P [1101] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
S [1103] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1104] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [1104] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1105] send infusion_flow_rate.itm via infusion_flow_rate
Q [1106] << KVO_RATE() and PB_DURATION_A() >>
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
P [1106] << KVO_RATE() and PB_DURATION_A() >>
S [1107] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1108] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [1108] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1109] send Pumping_Mode.itm via Pumping_Mode
Q [532] << KVO_RATE() and PB_DURATION_A() >>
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
P [522] << (PB_RATE() and PB_DURATION_A())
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
S [1119] accept AadlEvent via pump_at_KVO_rate
Q [1120] << PB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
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
P [1120] << PB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1122] assign la := iPCA_Types::LastAction::KVOalarm
Q [1123] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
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
P [1123] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
S [1125] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1126] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [1126] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1127] send infusion_flow_rate.itm via infusion_flow_rate
Q [1128] << KVO_RATE() and PB_DURATION_A() >>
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
P [1128] << KVO_RATE() and PB_DURATION_A() >>
S [1129] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1130] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [1130] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1131] send Pumping_Mode.itm via Pumping_Mode
Q [532] << KVO_RATE() and PB_DURATION_A() >>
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
P [520] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [1141] accept AadlEvent via halt_infusion
Q [1142] << BASAL_RATE_A() and PB_DURATION_A() and halt_infusion@now >>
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
P [1142] << BASAL_RATE_A() and PB_DURATION_A() and halt_infusion@now >>
S [1144] assign la := iPCA_Types::LastAction::StopButton
Q [1145] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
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
P [1145] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
S [1147] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1148] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1148] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1149] send infusion_flow_rate.itm via infusion_flow_rate
Q [1150] << HALT() and PB_DURATION_A() >>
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
P [1150] << HALT() and PB_DURATION_A() >>
S [1151] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1152] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1152] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1153] send Pumping_Mode.itm via Pumping_Mode
Q [518] << HALT() and PB_DURATION_A() >>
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
P [522] << (PB_RATE() and PB_DURATION_A())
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
S [1163] accept AadlEvent via halt_infusion
Q [1164] << PB_RATE() and PB_DURATION_A() and halt_infusion@now >>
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
P [1164] << PB_RATE() and PB_DURATION_A() and halt_infusion@now >>
S [1166] assign la := iPCA_Types::LastAction::StopButton
Q [1167] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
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
P [1167] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
S [1169] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1170] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1170] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1171] send infusion_flow_rate.itm via infusion_flow_rate
Q [1172] << HALT() and PB_DURATION_A() >>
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
P [1172] << HALT() and PB_DURATION_A() >>
S [1173] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1174] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1174] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1175] send Pumping_Mode.itm via Pumping_Mode
Q [518] << HALT() and PB_DURATION_A() >>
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
P [526] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [1185] accept AadlEvent via halt_infusion
Q [1186] << CCB_RATE() and PB_DURATION_A() and halt_infusion@now >>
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
P [1186] << CCB_RATE() and PB_DURATION_A() and halt_infusion@now >>
S [1188] assign la := iPCA_Types::LastAction::StopButton
Q [1189] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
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
P [1189] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
S [1191] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1192] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1192] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1193] send infusion_flow_rate.itm via infusion_flow_rate
Q [1194] << HALT() and PB_DURATION_A() >>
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
P [1194] << HALT() and PB_DURATION_A() >>
S [1195] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1196] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1196] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1197] send Pumping_Mode.itm via Pumping_Mode
Q [518] << HALT() and PB_DURATION_A() >>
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
P [529] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [1207] accept AadlEvent via halt_infusion
Q [1208] << PB_RATE() and PB_DURATION_A() and halt_infusion@now >>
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
P [1208] << PB_RATE() and PB_DURATION_A() and halt_infusion@now >>
S [1210] assign la := iPCA_Types::LastAction::StopButton
Q [1211] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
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
P [1211] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
S [1213] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1214] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1214] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1215] send infusion_flow_rate.itm via infusion_flow_rate
Q [1216] << HALT() and PB_DURATION_A() >>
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
P [1216] << HALT() and PB_DURATION_A() >>
S [1217] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1218] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1218] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1219] send Pumping_Mode.itm via Pumping_Mode
Q [518] << HALT() and PB_DURATION_A() >>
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
P [532] << (KVO_RATE() and PB_DURATION_A())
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
S [1229] accept AadlEvent via halt_infusion
Q [1230] << KVO_RATE() and PB_DURATION_A() and halt_infusion@now >>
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
P [1230] << KVO_RATE() and PB_DURATION_A() and halt_infusion@now >>
S [1232] assign la := iPCA_Types::LastAction::StopButton
Q [1233] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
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
P [1233] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
S [1235] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1236] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1236] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1237] send infusion_flow_rate.itm via infusion_flow_rate
Q [1238] << HALT() and PB_DURATION_A() >>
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
P [1238] << HALT() and PB_DURATION_A() >>
S [1239] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1240] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1240] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1241] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [518] << (HALT() and PB_DURATION_A())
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
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                           >>
S [1251] accept AadlEvent via hw_detected_failure
Q [1252] << HALT() and PB_DURATION_A() and hw_detected_failure@now >>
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
P [1252] << HALT() and PB_DURATION_A() and hw_detected_failure@now >>
S [1254] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1255] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1255] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1257] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1258] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1258] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1259] send infusion_flow_rate.itm via infusion_flow_rate
Q [1260] << HALT() and PB_DURATION_A() >>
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
P [1260] << HALT() and PB_DURATION_A() >>
S [1261] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1262] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1262] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1263] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [518] << (HALT() and PB_DURATION_A())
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
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                           >>
S [1273] accept AadlEvent via stop_pumping_completely
Q [1274] << HALT() and PB_DURATION_A() and stop_pumping_completely@now >>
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
P [1274] << HALT() and PB_DURATION_A() and stop_pumping_completely@now >>
S [1276] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1277] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1277] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1279] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1280] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1280] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1281] send infusion_flow_rate.itm via infusion_flow_rate
Q [1282] << HALT() and PB_DURATION_A() >>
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
P [1282] << HALT() and PB_DURATION_A() >>
S [1283] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1284] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1284] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1285] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [516] << (PRIME_RATE() and PB_DURATION_A())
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
S [1295] accept AadlEvent via hw_detected_failure
Q [1296] << PRIME_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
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
P [1296] << PRIME_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
S [1298] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1299] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1299] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1301] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1302] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1302] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1303] send infusion_flow_rate.itm via infusion_flow_rate
Q [1304] << HALT() and PB_DURATION_A() >>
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
P [1304] << HALT() and PB_DURATION_A() >>
S [1305] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1306] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1306] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1307] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [516] << (PRIME_RATE() and PB_DURATION_A())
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
S [1317] accept AadlEvent via stop_pumping_completely
Q [1318] << PRIME_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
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
P [1318] << PRIME_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
S [1320] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1321] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1321] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1323] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1324] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1324] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1325] send infusion_flow_rate.itm via infusion_flow_rate
Q [1326] << HALT() and PB_DURATION_A() >>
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
P [1326] << HALT() and PB_DURATION_A() >>
S [1327] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1328] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1328] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1329] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [532] << (KVO_RATE() and PB_DURATION_A())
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
S [1339] accept AadlEvent via hw_detected_failure
Q [1340] << KVO_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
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
P [1340] << KVO_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
S [1342] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1343] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1343] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1345] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1346] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1346] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1347] send infusion_flow_rate.itm via infusion_flow_rate
Q [1348] << HALT() and PB_DURATION_A() >>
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
P [1348] << HALT() and PB_DURATION_A() >>
S [1349] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1350] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1350] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1351] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [532] << (KVO_RATE() and PB_DURATION_A())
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
S [1361] accept AadlEvent via stop_pumping_completely
Q [1362] << KVO_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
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
P [1362] << KVO_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
S [1364] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1365] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1365] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1367] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1368] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1368] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1369] send infusion_flow_rate.itm via infusion_flow_rate
Q [1370] << HALT() and PB_DURATION_A() >>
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
P [1370] << HALT() and PB_DURATION_A() >>
S [1371] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1372] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1372] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1373] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [518] << (HALT() and PB_DURATION_A())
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
                                               I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                           >>
S [1383] accept AadlEvent via pump_at_KVO_rate
Q [1384] << HALT() and PB_DURATION_A() and pump_at_KVO_rate@now >>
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
P [1384] << HALT() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1386] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1387] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1387] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1389] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1390] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1390] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1391] send infusion_flow_rate.itm via infusion_flow_rate
Q [1392] << HALT() and PB_DURATION_A() >>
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
P [1392] << HALT() and PB_DURATION_A() >>
S [1393] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1394] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1394] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1395] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [516] << (PRIME_RATE() and PB_DURATION_A())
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
S [1405] accept AadlEvent via pump_at_KVO_rate
Q [1406] << PRIME_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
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
P [1406] << PRIME_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1408] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1409] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1409] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1411] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1412] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1412] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1413] send infusion_flow_rate.itm via infusion_flow_rate
Q [1414] << HALT() and PB_DURATION_A() >>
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
P [1414] << HALT() and PB_DURATION_A() >>
S [1415] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1416] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1416] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1417] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [520] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [1427] accept AadlEvent via network_KVO_rate
Q [1428] << BASAL_RATE_A() and PB_DURATION_A() and network_KVO_rate@now >>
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
P [1428] << BASAL_RATE_A() and PB_DURATION_A() and network_KVO_rate@now >>
S [1430] assign la := iPCA_Types::LastAction::KVOcommand
Q [1431] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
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
P [1431] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
S [1433] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1434] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [1434] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1435] send infusion_flow_rate.itm via infusion_flow_rate
Q [1436] << KVO_RATE() and PB_DURATION_A() >>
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
P [1436] << KVO_RATE() and PB_DURATION_A() >>
S [1437] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1438] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [1438] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1439] send Pumping_Mode.itm via Pumping_Mode
Q [534] << KVO_RATE() and PB_DURATION_A() >>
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
P [522] << (PB_RATE() and PB_DURATION_A())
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
S [1449] accept AadlEvent via network_KVO_rate
Q [1450] << PB_RATE() and PB_DURATION_A() and network_KVO_rate@now >>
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
P [1450] << PB_RATE() and PB_DURATION_A() and network_KVO_rate@now >>
S [1452] assign la := iPCA_Types::LastAction::KVOcommand
Q [1453] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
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
P [1453] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
S [1455] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1456] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [1456] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1457] send infusion_flow_rate.itm via infusion_flow_rate
Q [1458] << KVO_RATE() and PB_DURATION_A() >>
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
P [1458] << KVO_RATE() and PB_DURATION_A() >>
S [1459] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1460] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [1460] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1461] send Pumping_Mode.itm via Pumping_Mode
Q [534] << KVO_RATE() and PB_DURATION_A() >>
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
P [526] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [1471] accept AadlEvent via network_KVO_rate
Q [1472] << CCB_RATE() and PB_DURATION_A() and network_KVO_rate@now >>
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
P [1472] << CCB_RATE() and PB_DURATION_A() and network_KVO_rate@now >>
S [1474] assign la := iPCA_Types::LastAction::KVOcommand
Q [1475] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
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
P [1475] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
S [1477] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1478] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [1478] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1479] send infusion_flow_rate.itm via infusion_flow_rate
Q [1480] << KVO_RATE() and PB_DURATION_A() >>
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
P [1480] << KVO_RATE() and PB_DURATION_A() >>
S [1481] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1482] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [1482] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1483] send Pumping_Mode.itm via Pumping_Mode
Q [534] << KVO_RATE() and PB_DURATION_A() >>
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
P [529] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [1493] accept AadlEvent via network_KVO_rate
Q [1494] << PB_RATE() and PB_DURATION_A() and network_KVO_rate@now >>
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
P [1494] << PB_RATE() and PB_DURATION_A() and network_KVO_rate@now >>
S [1496] assign la := iPCA_Types::LastAction::KVOcommand
Q [1497] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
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
P [1497] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
S [1499] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1500] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [1500] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1501] send infusion_flow_rate.itm via infusion_flow_rate
Q [1502] << KVO_RATE() and PB_DURATION_A() >>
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
P [1502] << KVO_RATE() and PB_DURATION_A() >>
S [1503] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1504] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [1504] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1505] send Pumping_Mode.itm via Pumping_Mode
Q [534] << KVO_RATE() and PB_DURATION_A() >>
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
P [534] << (KVO_RATE() and PB_DURATION_A())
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
S [1515] accept AadlEvent via begin_infusion
Q [1516] << KVO_RATE() and PB_DURATION_A() and begin_infusion@now >>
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
P [1516] << KVO_RATE() and PB_DURATION_A() and begin_infusion@now >>
S [1517] assign la := iPCA_Types::LastAction::StartButton
Q [1518] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY()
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
P [1518] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY()
                and PB_DURATION_A() >>
S [1520] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [1521] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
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
P [1521] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
S [1522] send infusion_flow_rate.itm via infusion_flow_rate
Q [1523] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [1523] << BASAL_RATE_A() and PB_DURATION_A() >>
S [1524] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal
Q [1525] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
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
P [1525] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
S [1526] send Pumping_Mode.itm via Pumping_Mode
Q [520] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [534] << (KVO_RATE() and PB_DURATION_A())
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
S [1536] accept AadlEvent via pump_at_KVO_rate
Q [1537] << KVO_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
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
P [1537] << KVO_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1539] assign la := iPCA_Types::LastAction::KVOalarm
Q [1540] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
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
P [1540] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
S [1542] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1543] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [1543] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1544] send infusion_flow_rate.itm via infusion_flow_rate
Q [1545] << KVO_RATE() and PB_DURATION_A() >>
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
P [1545] << KVO_RATE() and PB_DURATION_A() >>
S [1546] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1547] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [1547] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1548] send Pumping_Mode.itm via Pumping_Mode
Q [532] << KVO_RATE() and PB_DURATION_A() >>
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
P [534] << (KVO_RATE() and PB_DURATION_A())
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
S [1558] accept AadlEvent via hw_detected_failure
Q [1559] << KVO_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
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
P [1559] << KVO_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
S [1561] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1562] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1562] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1564] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1565] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1565] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1566] send infusion_flow_rate.itm via infusion_flow_rate
Q [1567] << HALT() and PB_DURATION_A() >>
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
P [1567] << HALT() and PB_DURATION_A() >>
S [1568] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1569] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1569] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1570] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [534] << (KVO_RATE() and PB_DURATION_A())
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
S [1580] accept AadlEvent via stop_pumping_completely
Q [1581] << KVO_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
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
P [1581] << KVO_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
S [1583] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1584] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1584] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1586] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1587] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1587] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1588] send infusion_flow_rate.itm via infusion_flow_rate
Q [1589] << HALT() and PB_DURATION_A() >>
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
P [1589] << HALT() and PB_DURATION_A() >>
S [1590] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1591] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1591] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1592] send Pumping_Mode.itm via Pumping_Mode
Q [536] << HALT() >>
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
P [534] << (KVO_RATE() and PB_DURATION_A())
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
S [1602] accept AadlEvent via halt_infusion
Q [1603] << KVO_RATE() and PB_DURATION_A() and halt_infusion@now >>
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
P [1603] << KVO_RATE() and PB_DURATION_A() and halt_infusion@now >>
S [1605] assign la := iPCA_Types::LastAction::StopButton
Q [1606] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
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
P [1606] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
S [1608] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1609] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1609] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1610] send infusion_flow_rate.itm via infusion_flow_rate
Q [1611] << HALT() and PB_DURATION_A() >>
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
P [1611] << HALT() and PB_DURATION_A() >>
S [1612] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1613] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1613] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1614] send Pumping_Mode.itm via Pumping_Mode
Q [518] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpNetworkKVORate.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end PCA_1.Rate_Controller.i
