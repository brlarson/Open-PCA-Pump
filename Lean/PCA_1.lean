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
P [527] << RxOKAY() >>
S [526] ->
Q [575] << ((realOf(I[[patient_bolus_rate::itm::value,now]]) <= 0)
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
P [539] << BASAL_RATE_A() and PB_DURATION_A() >>
S [538] ->
Q [768] << (((realOf(I[[Rate_Controller::square_duration,now]]) <= 0.0)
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
P [564] << (begin_infusion@now and (exists v~Item that
                                      v in I[[begin_infusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(WaitForRx) ., now are
                  not (begin_infusion@u and (exists v~Item that
                                               v in
                                                  I[[begin_infusion::incomingBuffer::elements,u]])))
                                                   >>
S [569] accept AadlEvent via begin_infusion
Q [570] << begin_infusion@now >>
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
P [570] << begin_infusion@now >>
S [571] ->
Q [527] << RxOKAY() >>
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
P [527] << RxOKAY()
           and ((realOf(I[[patient_bolus_rate::itm::value,now]]) > 0)
               and (realOf(I[[square_bolus_rate::itm::value,now]]) > 0)) >>
S [587] assign pb_duration := vtbi.itm.value / patient_bolus_rate.itm.value
Q [588] << RxOKAY() and PB_DURATION_A() >>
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
P [588] << RxOKAY() and PB_DURATION_A() >>
S [589] assign square_duration := vtbi.itm.value / square_bolus_rate.itm.value
Q [590] << RxOKAY() and PB_DURATION_A() >>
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
P [529] << (RxOKAY() and PB_DURATION_A())
           and (begin_priming@now and (exists v~Item that
                                         v in I[[begin_priming::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(RxApproved) ., now are
                  not (begin_priming@u and (exists v~Item that
                                              v in I[[begin_priming::incomingBuffer::elements,u]])))
                                                  >>
S [600] accept AadlEvent via begin_priming
Q [601] << RxOKAY() and PB_DURATION_A() and begin_priming@now >>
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
P [601] << RxOKAY() and PB_DURATION_A() and begin_priming@now >>
S [602] assign la := iPCA_Types::LastAction::StartPriming
Q [603] << begin_priming@now and RxOKAY() and I[[Rate_Controller::la,now]] =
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
P [603] << begin_priming@now and RxOKAY() and I[[Rate_Controller::la,now]] =
               LastAction::StartPriming and PB_DURATION_A() >>
S [605] assign infusion_flow_rate.itm.value := props.Prime_Rate
Q [606] << RxOKAY() and PB_DURATION_A() and PRIME_RATE() and RATE_OUT() >>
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
P [606] << RxOKAY() and PB_DURATION_A() and PRIME_RATE() and RATE_OUT() >>
S [607] send infusion_flow_rate.itm via infusion_flow_rate
Q [608] << RxOKAY() and PB_DURATION_A() and PRIME_RATE() >>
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
P [608] << RxOKAY() and PB_DURATION_A() and PRIME_RATE() >>
S [609] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming
Q [610] << RxOKAY() and PB_DURATION_A() and PRIME_RATE() and MODE_OUT() >>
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
P [610] << RxOKAY() and PB_DURATION_A() and PRIME_RATE() and MODE_OUT() >>
S [611] send Pumping_Mode.itm via Pumping_Mode
Q [531] << PRIME_RATE() and PB_DURATION_A() >>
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
P [531] << (PRIME_RATE() and PB_DURATION_A())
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
S [621] accept AadlEvent via end_priming
Q [622] << PRIME_RATE() and PB_DURATION_A() and end_priming@now >>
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
P [622] << PRIME_RATE() and PB_DURATION_A() and end_priming@now >>
S [624] assign la := iPCA_Types::LastAction::EndPriming
Q [625] << PB_DURATION_A() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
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
P [625] << PB_DURATION_A() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
S [627] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [628] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [628] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [629] send infusion_flow_rate.itm via infusion_flow_rate
Q [630] << HALT() and PB_DURATION_A() >>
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
P [630] << HALT() and PB_DURATION_A() >>
S [631] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [632] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [632] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [633] send Pumping_Mode.itm via Pumping_Mode
Q [533] << HALT() and PB_DURATION_A() >>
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
P [531] << (PRIME_RATE() and PB_DURATION_A())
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
S [643] assign la := iPCA_Types::LastAction::EndPriming
Q [644] << PB_DURATION_A() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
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
P [644] << PB_DURATION_A() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
S [646] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [647] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [647] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [648] send infusion_flow_rate.itm via infusion_flow_rate
Q [649] << HALT() and PB_DURATION_A() >>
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
P [649] << HALT() and PB_DURATION_A() >>
S [650] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [651] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [651] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [652] send Pumping_Mode.itm via Pumping_Mode
Q [533] << HALT() and PB_DURATION_A() >>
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
P [533] << (HALT() and PB_DURATION_A())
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
S [662] accept AadlEvent via begin_priming
Q [663] << HALT() and PB_DURATION_A() and begin_priming@now >>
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
P [663] << HALT() and PB_DURATION_A() and begin_priming@now >>
S [664] assign la := iPCA_Types::LastAction::StartPriming
Q [665] << begin_priming@now and PB_DURATION_A() and I[[Rate_Controller::la,now]] =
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
P [665] << begin_priming@now and PB_DURATION_A() and I[[Rate_Controller::la,now]] =
               LastAction::StartPriming >>
S [667] assign infusion_flow_rate.itm.value := props.Prime_Rate
Q [668] << PRIME_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [668] << PRIME_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [669] send infusion_flow_rate.itm via infusion_flow_rate
Q [670] << PRIME_RATE() and PB_DURATION_A() >>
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
P [670] << PRIME_RATE() and PB_DURATION_A() >>
S [671] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming
Q [672] << PRIME_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [672] << PRIME_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [673] send Pumping_Mode.itm via Pumping_Mode
Q [531] << PRIME_RATE() and PB_DURATION_A() >>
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
P [533] << (HALT() and PB_DURATION_A())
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
S [683] accept AadlEvent via begin_infusion
Q [684] << HALT() and PB_DURATION_A() and begin_infusion@now >>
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
P [684] << HALT() and PB_DURATION_A() and begin_infusion@now >>
S [685] assign la := iPCA_Types::LastAction::StartButton
Q [686] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY()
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
P [686] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY()
               and PB_DURATION_A() >>
S [688] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [689] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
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
P [689] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
S [690] send infusion_flow_rate.itm via infusion_flow_rate
Q [691] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [691] << BASAL_RATE_A() and PB_DURATION_A() >>
S [692] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal
Q [693] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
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
P [693] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
S [694] send Pumping_Mode.itm via Pumping_Mode
Q [535] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [535] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [704] accept AadlEvent via patient_request_not_too_soon
Q [705] << BASAL_RATE_A() and PB_DURATION_A() and patient_request_not_too_soon@now >>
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
P [705] << BASAL_RATE_A() and PB_DURATION_A() and patient_request_not_too_soon@now >>
S [707] assign la := iPCA_Types::LastAction::PatientButton
Q [708] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and PB_DURATION_A() >>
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
P [708] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and PB_DURATION_A() >>
S [710] assign infusion_flow_rate.itm.value :=
            if patient_bolus_rate.itm.value + basal_rate.itm.value - props.Max_Rate <= 0.0 [SI::mL/SI::h]
            ? patient_bolus_rate.itm.value + basal_rate.itm.value else props.Max_Rate
Q [713] << PB_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [713] << PB_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [714] send infusion_flow_rate.itm via infusion_flow_rate
Q [715] << PB_RATE() and PB_DURATION_A() >>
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
P [715] << PB_RATE() and PB_DURATION_A() >>
S [716] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Patient_Bolus
Q [717] << PB_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [717] << PB_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [718] send Pumping_Mode.itm via Pumping_Mode
Q [537] << PB_RATE() and PB_DURATION_A() >>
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
P [537] << (PB_RATE() and PB_DURATION_A())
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
S [728] assign la := iPCA_Types::LastAction::ResumeBasal
Q [729] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and PB_DURATION_A() >>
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
P [729] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and PB_DURATION_A() >>
S [731] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [732] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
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
P [732] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
S [733] send infusion_flow_rate.itm via infusion_flow_rate
Q [734] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [734] << BASAL_RATE_A() and PB_DURATION_A() >>
S [735] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal
Q [736] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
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
P [736] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
S [737] send Pumping_Mode.itm via Pumping_Mode
Q [535] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [535] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [747] accept AadlEvent via cp_bolus_duration
Q [748] << BASAL_RATE_A() and PB_DURATION_A() and cp_bolus_duration@now >>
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
P [748] << BASAL_RATE_A() and PB_DURATION_A() and cp_bolus_duration@now >>
S [750] assign square_duration := cp_bolus_duration.itm.value
Q [751] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [535] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [761] accept AadlEvent via cp_clinician_request_bolus
Q [762] << BASAL_RATE_A() and PB_DURATION_A() and cp_clinician_request_bolus@now >>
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
P [762] << BASAL_RATE_A() and PB_DURATION_A() and cp_clinician_request_bolus@now >>
S [764] ->
Q [539] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [539] << (BASAL_RATE_A() and PB_DURATION_A())
           and (((realOf(I[[Rate_Controller::square_duration,now]]) <= 0.0)
               or (realOf(I[[Rate_Controller::square_duration,now]]) <
               realOf(I[[minimum_time_between_bolus::itm::value,now]])))
               or (realOf(I[[Rate_Controller::square_duration,now]]) > 21600)) >>
S [775] send new AadlEvent() via bolus_refused
Q [535] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [539] << (BASAL_RATE_A() and PB_DURATION_A())
           and (((realOf(I[[Rate_Controller::square_duration,now]]) > 0.0)
               and (realOf(I[[Rate_Controller::square_duration,now]]) >=
               realOf(I[[minimum_time_between_bolus::itm::value,now]])))
               and (realOf(I[[Rate_Controller::square_duration,now]]) <= 21600)) >>
S [787] assign square_remaining := square_duration / 1 [SI::s]
Q [788] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [788] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [789] assign tla := seconds(localClock.currentTime)
Q [790] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [790] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [791] assign la := iPCA_Types::LastAction::StartSquareBolus
Q [792] << I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus and PB_DURATION_A()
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
P [792] << I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus and PB_DURATION_A()
               and BOLUS_DURATION_IN_LIMITS() >>
S [795] assign infusion_flow_rate.itm.value :=
            if vtbi.itm.value / square_duration + basal_rate.itm.value - props.Max_Rate <= 0.0 [SI::mL/SI::h]
            ? vtbi.itm.value / square_duration + basal_rate.itm.value else props.Max_Rate
Q [798] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>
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
P [798] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>
S [800] send infusion_flow_rate.itm via infusion_flow_rate
Q [801] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [801] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [803] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Clinician_Bolus
Q [804] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>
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
P [804] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>
S [806] send Pumping_Mode.itm via Pumping_Mode
Q [541] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [541] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [816] assign la := iPCA_Types::LastAction::ResumeBasal
Q [817] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and PB_DURATION_A() >>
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
P [817] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and PB_DURATION_A() >>
S [819] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [820] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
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
P [820] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
S [821] send infusion_flow_rate.itm via infusion_flow_rate
Q [822] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [822] << BASAL_RATE_A() and PB_DURATION_A() >>
S [823] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal
Q [824] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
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
P [824] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
S [825] send Pumping_Mode.itm via Pumping_Mode
Q [535] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [541] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [835] accept AadlEvent via patient_request_not_too_soon
Q [836] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS()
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
P [836] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS()
               and patient_request_not_too_soon@now >>
S [839] assign square_remaining :=
            (square_remaining - (seconds(localClock.currentTime) - tla)) as Domain::DurationInSeconds
Q [841] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [841] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [842] assign la := iPCA_Types::LastAction::PatientButton
Q [843] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and PB_DURATION_A()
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
P [843] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and PB_DURATION_A()
               and BOLUS_DURATION_IN_LIMITS() >>
S [846] assign infusion_flow_rate.itm.value :=
            if patient_bolus_rate.itm.value + basal_rate.itm.value - props.Max_Rate <= 0.0 [SI::mL/SI::h]
            ? patient_bolus_rate.itm.value + basal_rate.itm.value else props.Max_Rate
Q [849] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>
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
P [849] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>
S [851] send infusion_flow_rate.itm via infusion_flow_rate
Q [852] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [852] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [854] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Patient_Bolus
Q [855] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>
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
P [855] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>
S [857] send Pumping_Mode.itm via Pumping_Mode
Q [544] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [544] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [867] assign tla := seconds(localClock.currentTime)
Q [868] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [868] << PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [869] assign la := iPCA_Types::LastAction::ResumeSquareBolus
Q [870] << I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus and PB_DURATION_A()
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
P [870] << I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus and PB_DURATION_A()
               and BOLUS_DURATION_IN_LIMITS() >>
S [873] assign infusion_flow_rate.itm.value :=
            if vtbi.itm.value / square_duration + basal_rate.itm.value - props.Max_Rate <= 0.0 [SI::mL/SI::h]
            ? vtbi.itm.value / square_duration + basal_rate.itm.value else props.Max_Rate
Q [876] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>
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
P [876] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>
S [878] send infusion_flow_rate.itm via infusion_flow_rate
Q [879] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [879] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
S [881] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Clinician_Bolus
Q [882] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>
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
P [882] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>
S [884] send Pumping_Mode.itm via Pumping_Mode
Q [541] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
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
P [544] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [894] accept AadlEvent via hw_detected_failure
Q [895] << PB_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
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
P [895] << PB_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
S [897] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [898] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [898] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [900] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [901] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [901] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [902] send infusion_flow_rate.itm via infusion_flow_rate
Q [903] << HALT() and PB_DURATION_A() >>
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
P [903] << HALT() and PB_DURATION_A() >>
S [904] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [905] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [905] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [906] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [544] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [916] accept AadlEvent via stop_pumping_completely
Q [917] << PB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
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
P [917] << PB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
S [919] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [920] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [920] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [922] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [923] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [923] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [924] send infusion_flow_rate.itm via infusion_flow_rate
Q [925] << HALT() and PB_DURATION_A() >>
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
P [925] << HALT() and PB_DURATION_A() >>
S [926] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [927] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [927] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [928] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [541] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [938] accept AadlEvent via hw_detected_failure
Q [939] << CCB_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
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
P [939] << CCB_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
S [941] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [942] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [942] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [944] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [945] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [945] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [946] send infusion_flow_rate.itm via infusion_flow_rate
Q [947] << HALT() and PB_DURATION_A() >>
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
P [947] << HALT() and PB_DURATION_A() >>
S [948] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [949] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [949] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [950] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [541] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [960] accept AadlEvent via stop_pumping_completely
Q [961] << CCB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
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
P [961] << CCB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
S [963] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [964] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [964] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [966] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [967] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [967] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [968] send infusion_flow_rate.itm via infusion_flow_rate
Q [969] << HALT() and PB_DURATION_A() >>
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
P [969] << HALT() and PB_DURATION_A() >>
S [970] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [971] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [971] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [972] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [535] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [982] accept AadlEvent via hw_detected_failure
Q [983] << BASAL_RATE_A() and PB_DURATION_A() and hw_detected_failure@now >>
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
P [983] << BASAL_RATE_A() and PB_DURATION_A() and hw_detected_failure@now >>
S [985] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [986] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [986] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [988] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [989] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [989] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [990] send infusion_flow_rate.itm via infusion_flow_rate
Q [991] << HALT() and PB_DURATION_A() >>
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
P [991] << HALT() and PB_DURATION_A() >>
S [992] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [993] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [993] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [994] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [535] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [1004] accept AadlEvent via stop_pumping_completely
Q [1005] << BASAL_RATE_A() and PB_DURATION_A() and stop_pumping_completely@now >>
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
P [1005] << BASAL_RATE_A() and PB_DURATION_A() and stop_pumping_completely@now >>
S [1007] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1008] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1008] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1010] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1011] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1011] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1012] send infusion_flow_rate.itm via infusion_flow_rate
Q [1013] << HALT() and PB_DURATION_A() >>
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
P [1013] << HALT() and PB_DURATION_A() >>
S [1014] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1015] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1015] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1016] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [537] << (PB_RATE() and PB_DURATION_A())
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
S [1026] accept AadlEvent via hw_detected_failure
Q [1027] << PB_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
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
P [1027] << PB_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
S [1029] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1030] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1030] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1032] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1033] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1033] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1034] send infusion_flow_rate.itm via infusion_flow_rate
Q [1035] << HALT() and PB_DURATION_A() >>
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
P [1035] << HALT() and PB_DURATION_A() >>
S [1036] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1037] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1037] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1038] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [537] << (PB_RATE() and PB_DURATION_A())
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
S [1048] accept AadlEvent via stop_pumping_completely
Q [1049] << PB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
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
P [1049] << PB_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
S [1051] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1052] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1052] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1054] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1055] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1055] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1056] send infusion_flow_rate.itm via infusion_flow_rate
Q [1057] << HALT() and PB_DURATION_A() >>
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
P [1057] << HALT() and PB_DURATION_A() >>
S [1058] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1059] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1059] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1060] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [544] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [1070] accept AadlEvent via pump_at_KVO_rate
Q [1071] << PB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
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
P [1071] << PB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1073] assign la := iPCA_Types::LastAction::KVOalarm
Q [1074] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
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
P [1074] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
S [1076] assign infusion_flow_rate.itm.value := props.KVO_Rate
Q [1077] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [1077] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1078] send infusion_flow_rate.itm via infusion_flow_rate
Q [1079] << KVO_RATE() and PB_DURATION_A() >>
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
P [1079] << KVO_RATE() and PB_DURATION_A() >>
S [1080] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1081] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [1081] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1082] send Pumping_Mode.itm via Pumping_Mode
Q [547] << KVO_RATE() and PB_DURATION_A() >>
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
P [541] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [1092] accept AadlEvent via pump_at_KVO_rate
Q [1093] << CCB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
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
P [1093] << CCB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1095] assign la := iPCA_Types::LastAction::KVOalarm
Q [1096] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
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
P [1096] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
S [1098] assign infusion_flow_rate.itm.value := props.KVO_Rate
Q [1099] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [1099] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1100] send infusion_flow_rate.itm via infusion_flow_rate
Q [1101] << KVO_RATE() and PB_DURATION_A() >>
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
P [1101] << KVO_RATE() and PB_DURATION_A() >>
S [1102] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1103] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [1103] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1104] send Pumping_Mode.itm via Pumping_Mode
Q [547] << KVO_RATE() and PB_DURATION_A() >>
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
P [535] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [1114] accept AadlEvent via pump_at_KVO_rate
Q [1115] << BASAL_RATE_A() and PB_DURATION_A() and pump_at_KVO_rate@now >>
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
P [1115] << BASAL_RATE_A() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1117] assign la := iPCA_Types::LastAction::KVOalarm
Q [1118] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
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
P [1118] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
S [1120] assign infusion_flow_rate.itm.value := props.KVO_Rate
Q [1121] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [1121] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1122] send infusion_flow_rate.itm via infusion_flow_rate
Q [1123] << KVO_RATE() and PB_DURATION_A() >>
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
P [1123] << KVO_RATE() and PB_DURATION_A() >>
S [1124] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1125] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [1125] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1126] send Pumping_Mode.itm via Pumping_Mode
Q [547] << KVO_RATE() and PB_DURATION_A() >>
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
P [537] << (PB_RATE() and PB_DURATION_A())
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
S [1136] accept AadlEvent via pump_at_KVO_rate
Q [1137] << PB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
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
P [1137] << PB_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1139] assign la := iPCA_Types::LastAction::KVOalarm
Q [1140] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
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
P [1140] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
S [1142] assign infusion_flow_rate.itm.value := props.KVO_Rate
Q [1143] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [1143] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1144] send infusion_flow_rate.itm via infusion_flow_rate
Q [1145] << KVO_RATE() and PB_DURATION_A() >>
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
P [1145] << KVO_RATE() and PB_DURATION_A() >>
S [1146] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1147] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [1147] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1148] send Pumping_Mode.itm via Pumping_Mode
Q [547] << KVO_RATE() and PB_DURATION_A() >>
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
P [535] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [1158] accept AadlEvent via halt_infusion
Q [1159] << BASAL_RATE_A() and PB_DURATION_A() and halt_infusion@now >>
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
P [1159] << BASAL_RATE_A() and PB_DURATION_A() and halt_infusion@now >>
S [1161] assign la := iPCA_Types::LastAction::StopButton
Q [1162] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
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
P [1162] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
S [1164] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1165] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1165] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1166] send infusion_flow_rate.itm via infusion_flow_rate
Q [1167] << HALT() and PB_DURATION_A() >>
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
P [1167] << HALT() and PB_DURATION_A() >>
S [1168] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1169] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1169] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1170] send Pumping_Mode.itm via Pumping_Mode
Q [533] << HALT() and PB_DURATION_A() >>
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
P [537] << (PB_RATE() and PB_DURATION_A())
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
S [1180] accept AadlEvent via halt_infusion
Q [1181] << PB_RATE() and PB_DURATION_A() and halt_infusion@now >>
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
P [1181] << PB_RATE() and PB_DURATION_A() and halt_infusion@now >>
S [1183] assign la := iPCA_Types::LastAction::StopButton
Q [1184] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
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
P [1184] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
S [1186] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1187] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1187] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1188] send infusion_flow_rate.itm via infusion_flow_rate
Q [1189] << HALT() and PB_DURATION_A() >>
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
P [1189] << HALT() and PB_DURATION_A() >>
S [1190] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1191] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1191] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1192] send Pumping_Mode.itm via Pumping_Mode
Q [533] << HALT() and PB_DURATION_A() >>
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
P [541] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [1202] accept AadlEvent via halt_infusion
Q [1203] << CCB_RATE() and PB_DURATION_A() and halt_infusion@now >>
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
P [1203] << CCB_RATE() and PB_DURATION_A() and halt_infusion@now >>
S [1205] assign la := iPCA_Types::LastAction::StopButton
Q [1206] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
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
P [1206] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
S [1208] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1209] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1209] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1210] send infusion_flow_rate.itm via infusion_flow_rate
Q [1211] << HALT() and PB_DURATION_A() >>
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
P [1211] << HALT() and PB_DURATION_A() >>
S [1212] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1213] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1213] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1214] send Pumping_Mode.itm via Pumping_Mode
Q [533] << HALT() and PB_DURATION_A() >>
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
P [544] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [1224] accept AadlEvent via halt_infusion
Q [1225] << PB_RATE() and PB_DURATION_A() and halt_infusion@now >>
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
P [1225] << PB_RATE() and PB_DURATION_A() and halt_infusion@now >>
S [1227] assign la := iPCA_Types::LastAction::StopButton
Q [1228] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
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
P [1228] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
S [1230] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1231] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1231] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1232] send infusion_flow_rate.itm via infusion_flow_rate
Q [1233] << HALT() and PB_DURATION_A() >>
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
P [1233] << HALT() and PB_DURATION_A() >>
S [1234] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1235] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1235] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1236] send Pumping_Mode.itm via Pumping_Mode
Q [533] << HALT() and PB_DURATION_A() >>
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
P [547] << (KVO_RATE() and PB_DURATION_A())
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
S [1246] accept AadlEvent via halt_infusion
Q [1247] << KVO_RATE() and PB_DURATION_A() and halt_infusion@now >>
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
P [1247] << KVO_RATE() and PB_DURATION_A() and halt_infusion@now >>
S [1249] assign la := iPCA_Types::LastAction::StopButton
Q [1250] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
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
P [1250] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
S [1252] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1253] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1253] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1254] send infusion_flow_rate.itm via infusion_flow_rate
Q [1255] << HALT() and PB_DURATION_A() >>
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
P [1255] << HALT() and PB_DURATION_A() >>
S [1256] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1257] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1257] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1258] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [533] << (HALT() and PB_DURATION_A())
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
S [1268] accept AadlEvent via hw_detected_failure
Q [1269] << HALT() and PB_DURATION_A() and hw_detected_failure@now >>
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
P [1269] << HALT() and PB_DURATION_A() and hw_detected_failure@now >>
S [1271] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1272] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1272] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1274] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1275] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1275] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1276] send infusion_flow_rate.itm via infusion_flow_rate
Q [1277] << HALT() and PB_DURATION_A() >>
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
P [1277] << HALT() and PB_DURATION_A() >>
S [1278] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1279] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1279] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1280] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [533] << (HALT() and PB_DURATION_A())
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
S [1290] accept AadlEvent via stop_pumping_completely
Q [1291] << HALT() and PB_DURATION_A() and stop_pumping_completely@now >>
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
P [1291] << HALT() and PB_DURATION_A() and stop_pumping_completely@now >>
S [1293] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1294] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1294] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1296] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1297] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1297] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1298] send infusion_flow_rate.itm via infusion_flow_rate
Q [1299] << HALT() and PB_DURATION_A() >>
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
P [1299] << HALT() and PB_DURATION_A() >>
S [1300] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1301] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1301] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1302] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [531] << (PRIME_RATE() and PB_DURATION_A())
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
S [1312] accept AadlEvent via hw_detected_failure
Q [1313] << PRIME_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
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
P [1313] << PRIME_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
S [1315] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1316] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1316] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1318] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1319] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1319] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1320] send infusion_flow_rate.itm via infusion_flow_rate
Q [1321] << HALT() and PB_DURATION_A() >>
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
P [1321] << HALT() and PB_DURATION_A() >>
S [1322] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1323] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1323] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1324] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [531] << (PRIME_RATE() and PB_DURATION_A())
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
S [1334] accept AadlEvent via stop_pumping_completely
Q [1335] << PRIME_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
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
P [1335] << PRIME_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
S [1337] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1338] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1338] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1340] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1341] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1341] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1342] send infusion_flow_rate.itm via infusion_flow_rate
Q [1343] << HALT() and PB_DURATION_A() >>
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
P [1343] << HALT() and PB_DURATION_A() >>
S [1344] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1345] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1345] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1346] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [547] << (KVO_RATE() and PB_DURATION_A())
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
S [1356] accept AadlEvent via hw_detected_failure
Q [1357] << KVO_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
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
P [1357] << KVO_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
S [1359] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1360] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1360] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1362] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1363] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1363] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1364] send infusion_flow_rate.itm via infusion_flow_rate
Q [1365] << HALT() and PB_DURATION_A() >>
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
P [1365] << HALT() and PB_DURATION_A() >>
S [1366] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1367] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1367] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1368] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [547] << (KVO_RATE() and PB_DURATION_A())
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
S [1378] accept AadlEvent via stop_pumping_completely
Q [1379] << KVO_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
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
P [1379] << KVO_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
S [1381] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1382] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1382] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1384] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1385] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1385] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1386] send infusion_flow_rate.itm via infusion_flow_rate
Q [1387] << HALT() and PB_DURATION_A() >>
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
P [1387] << HALT() and PB_DURATION_A() >>
S [1388] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1389] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1389] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1390] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [533] << (HALT() and PB_DURATION_A())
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
S [1400] accept AadlEvent via pump_at_KVO_rate
Q [1401] << HALT() and PB_DURATION_A() and pump_at_KVO_rate@now >>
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
P [1401] << HALT() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1403] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1404] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1404] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1406] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1407] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1407] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1408] send infusion_flow_rate.itm via infusion_flow_rate
Q [1409] << HALT() and PB_DURATION_A() >>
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
P [1409] << HALT() and PB_DURATION_A() >>
S [1410] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1411] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1411] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1412] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [531] << (PRIME_RATE() and PB_DURATION_A())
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
S [1422] accept AadlEvent via pump_at_KVO_rate
Q [1423] << PRIME_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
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
P [1423] << PRIME_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1425] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1426] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1426] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1428] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1429] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1429] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1430] send infusion_flow_rate.itm via infusion_flow_rate
Q [1431] << HALT() and PB_DURATION_A() >>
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
P [1431] << HALT() and PB_DURATION_A() >>
S [1432] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1433] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1433] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1434] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [535] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [1444] accept AadlEvent via network_KVO_rate
Q [1445] << BASAL_RATE_A() and PB_DURATION_A() and network_KVO_rate@now >>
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
P [1445] << BASAL_RATE_A() and PB_DURATION_A() and network_KVO_rate@now >>
S [1447] assign la := iPCA_Types::LastAction::KVOcommand
Q [1448] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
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
P [1448] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
S [1450] assign infusion_flow_rate.itm.value := props.KVO_Rate
Q [1451] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [1451] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1452] send infusion_flow_rate.itm via infusion_flow_rate
Q [1453] << KVO_RATE() and PB_DURATION_A() >>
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
P [1453] << KVO_RATE() and PB_DURATION_A() >>
S [1454] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1455] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [1455] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1456] send Pumping_Mode.itm via Pumping_Mode
Q [549] << KVO_RATE() and PB_DURATION_A() >>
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
P [537] << (PB_RATE() and PB_DURATION_A())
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
S [1466] accept AadlEvent via network_KVO_rate
Q [1467] << PB_RATE() and PB_DURATION_A() and network_KVO_rate@now >>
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
P [1467] << PB_RATE() and PB_DURATION_A() and network_KVO_rate@now >>
S [1469] assign la := iPCA_Types::LastAction::KVOcommand
Q [1470] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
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
P [1470] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
S [1472] assign infusion_flow_rate.itm.value := props.KVO_Rate
Q [1473] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [1473] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1474] send infusion_flow_rate.itm via infusion_flow_rate
Q [1475] << KVO_RATE() and PB_DURATION_A() >>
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
P [1475] << KVO_RATE() and PB_DURATION_A() >>
S [1476] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1477] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [1477] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1478] send Pumping_Mode.itm via Pumping_Mode
Q [549] << KVO_RATE() and PB_DURATION_A() >>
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
P [541] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [1488] accept AadlEvent via network_KVO_rate
Q [1489] << CCB_RATE() and PB_DURATION_A() and network_KVO_rate@now >>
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
P [1489] << CCB_RATE() and PB_DURATION_A() and network_KVO_rate@now >>
S [1491] assign la := iPCA_Types::LastAction::KVOcommand
Q [1492] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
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
P [1492] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
S [1494] assign infusion_flow_rate.itm.value := props.KVO_Rate
Q [1495] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [1495] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1496] send infusion_flow_rate.itm via infusion_flow_rate
Q [1497] << KVO_RATE() and PB_DURATION_A() >>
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
P [1497] << KVO_RATE() and PB_DURATION_A() >>
S [1498] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1499] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [1499] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1500] send Pumping_Mode.itm via Pumping_Mode
Q [549] << KVO_RATE() and PB_DURATION_A() >>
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
P [544] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [1510] accept AadlEvent via network_KVO_rate
Q [1511] << PB_RATE() and PB_DURATION_A() and network_KVO_rate@now >>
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
P [1511] << PB_RATE() and PB_DURATION_A() and network_KVO_rate@now >>
S [1513] assign la := iPCA_Types::LastAction::KVOcommand
Q [1514] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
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
P [1514] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and PB_DURATION_A() >>
S [1516] assign infusion_flow_rate.itm.value := props.KVO_Rate
Q [1517] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [1517] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1518] send infusion_flow_rate.itm via infusion_flow_rate
Q [1519] << KVO_RATE() and PB_DURATION_A() >>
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
P [1519] << KVO_RATE() and PB_DURATION_A() >>
S [1520] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1521] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [1521] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1522] send Pumping_Mode.itm via Pumping_Mode
Q [549] << KVO_RATE() and PB_DURATION_A() >>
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
P [549] << (KVO_RATE() and PB_DURATION_A())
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
S [1532] accept AadlEvent via begin_infusion
Q [1533] << KVO_RATE() and PB_DURATION_A() and begin_infusion@now >>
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
P [1533] << KVO_RATE() and PB_DURATION_A() and begin_infusion@now >>
S [1534] assign la := iPCA_Types::LastAction::StartButton
Q [1535] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY()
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
P [1535] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY()
                and PB_DURATION_A() >>
S [1537] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [1538] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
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
P [1538] << BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>
S [1539] send infusion_flow_rate.itm via infusion_flow_rate
Q [1540] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [1540] << BASAL_RATE_A() and PB_DURATION_A() >>
S [1541] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal
Q [1542] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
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
P [1542] << BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>
S [1543] send Pumping_Mode.itm via Pumping_Mode
Q [535] << BASAL_RATE_A() and PB_DURATION_A() >>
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
P [549] << (KVO_RATE() and PB_DURATION_A())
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
S [1553] accept AadlEvent via pump_at_KVO_rate
Q [1554] << KVO_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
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
P [1554] << KVO_RATE() and PB_DURATION_A() and pump_at_KVO_rate@now >>
S [1556] assign la := iPCA_Types::LastAction::KVOalarm
Q [1557] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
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
P [1557] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and PB_DURATION_A() >>
S [1559] assign infusion_flow_rate.itm.value := props.KVO_Rate
Q [1560] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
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
P [1560] << KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>
S [1561] send infusion_flow_rate.itm via infusion_flow_rate
Q [1562] << KVO_RATE() and PB_DURATION_A() >>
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
P [1562] << KVO_RATE() and PB_DURATION_A() >>
S [1563] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1564] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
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
P [1564] << KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>
S [1565] send Pumping_Mode.itm via Pumping_Mode
Q [547] << KVO_RATE() and PB_DURATION_A() >>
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
P [549] << (KVO_RATE() and PB_DURATION_A())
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
S [1575] accept AadlEvent via hw_detected_failure
Q [1576] << KVO_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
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
P [1576] << KVO_RATE() and PB_DURATION_A() and hw_detected_failure@now >>
S [1578] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1579] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1579] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1581] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1582] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1582] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1583] send infusion_flow_rate.itm via infusion_flow_rate
Q [1584] << HALT() and PB_DURATION_A() >>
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
P [1584] << HALT() and PB_DURATION_A() >>
S [1585] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1586] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1586] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1587] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [549] << (KVO_RATE() and PB_DURATION_A())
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
S [1597] accept AadlEvent via stop_pumping_completely
Q [1598] << KVO_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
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
P [1598] << KVO_RATE() and PB_DURATION_A() and stop_pumping_completely@now >>
S [1600] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1601] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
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
P [1601] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and PB_DURATION_A() >>
S [1603] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1604] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1604] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1605] send infusion_flow_rate.itm via infusion_flow_rate
Q [1606] << HALT() and PB_DURATION_A() >>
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
P [1606] << HALT() and PB_DURATION_A() >>
S [1607] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1608] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1608] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1609] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [549] << (KVO_RATE() and PB_DURATION_A())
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
S [1619] accept AadlEvent via halt_infusion
Q [1620] << KVO_RATE() and PB_DURATION_A() and halt_infusion@now >>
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
P [1620] << KVO_RATE() and PB_DURATION_A() and halt_infusion@now >>
S [1622] assign la := iPCA_Types::LastAction::StopButton
Q [1623] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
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
P [1623] << I[[Rate_Controller::la,now]] = LastAction::StopButton and PB_DURATION_A() >>
S [1625] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1626] << HALT() and PB_DURATION_A() and RATE_OUT() >>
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
P [1626] << HALT() and PB_DURATION_A() and RATE_OUT() >>
S [1627] send infusion_flow_rate.itm via infusion_flow_rate
Q [1628] << HALT() and PB_DURATION_A() >>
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
P [1628] << HALT() and PB_DURATION_A() >>
S [1629] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1630] << HALT() and PB_DURATION_A() and MODE_OUT() >>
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
P [1630] << HALT() and PB_DURATION_A() and MODE_OUT() >>
S [1631] send Pumping_Mode.itm via Pumping_Mode
Q [533] << HALT() and PB_DURATION_A() >>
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
P [533] << (HALT() and PB_DURATION_A())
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
S [1641] accept AadlEvent via begin_flushing
Q [1642] << HALT() and begin_flushing@now >>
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
P [1642] << HALT() and begin_flushing@now >>
S [1643] assign la := iPCA_Types::LastAction::StartPriming
Q [1644] << begin_flushing@now and I[[Rate_Controller::la,now]] = LastAction::StartPriming >>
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
P [1644] << begin_flushing@now and I[[Rate_Controller::la,now]] = LastAction::StartPriming >>
S [1646] assign infusion_flow_rate.itm.value := props.Prime_Rate
Q [1647] << PRIME_RATE() and RATE_OUT() >>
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
P [1647] << PRIME_RATE() and RATE_OUT() >>
S [1648] send infusion_flow_rate.itm via infusion_flow_rate
Q [1649] << PRIME_RATE() >>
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
P [1649] << PRIME_RATE() >>
S [1650] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming
Q [1651] << PRIME_RATE() and MODE_OUT() >>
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
P [1651] << PRIME_RATE() and MODE_OUT() >>
S [1652] send Pumping_Mode.itm via Pumping_Mode
Q [553] << PRIME_RATE() >>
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
P [551] << HALT()
           and (begin_flushing@now and (exists v~Item that
                                          v in I[[begin_flushing::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpingSuspended) ., now are
                  not (begin_flushing@u and (exists v~Item that
                                               v in
                                                  I[[begin_flushing::incomingBuffer::elements,u]])))
                                                   >>
S [1662] accept AadlEvent via begin_flushing
Q [1663] << HALT() and begin_flushing@now >>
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
P [1663] << HALT() and begin_flushing@now >>
S [1664] assign la := iPCA_Types::LastAction::StartPriming
Q [1665] << begin_flushing@now and I[[Rate_Controller::la,now]] = LastAction::StartPriming >>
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
P [1665] << begin_flushing@now and I[[Rate_Controller::la,now]] = LastAction::StartPriming >>
S [1667] assign infusion_flow_rate.itm.value := props.Prime_Rate
Q [1668] << PRIME_RATE() and RATE_OUT() >>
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
P [1668] << PRIME_RATE() and RATE_OUT() >>
S [1669] send infusion_flow_rate.itm via infusion_flow_rate
Q [1670] << PRIME_RATE() >>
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
P [1670] << PRIME_RATE() >>
S [1671] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming
Q [1672] << PRIME_RATE() and MODE_OUT() >>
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
P [1672] << PRIME_RATE() and MODE_OUT() >>
S [1673] send Pumping_Mode.itm via Pumping_Mode
Q [553] << PRIME_RATE() >>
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
P [553] << PRIME_RATE()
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
S [1683] accept AadlEvent via end_flushing
Q [1684] << PRIME_RATE() and end_flushing@now >>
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
P [1684] << PRIME_RATE() and end_flushing@now >>
S [1685] assign la := iPCA_Types::LastAction::EndPriming
Q [1686] << I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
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
P [1686] << I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
S [1687] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1688] << HALT() and RATE_OUT() >>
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
P [1688] << HALT() and RATE_OUT() >>
S [1689] send infusion_flow_rate.itm via infusion_flow_rate
Q [1690] << HALT() >>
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
P [1690] << HALT() >>
S [1691] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1692] << HALT() and MODE_OUT() >>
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
P [1692] << HALT() and MODE_OUT() >>
S [1693] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [553] << PRIME_RATE()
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
S [1703] accept AadlEvent via hw_detected_failure
Q [1704] << PRIME_RATE() and hw_detected_failure@now >>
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
P [1704] << PRIME_RATE() and hw_detected_failure@now >>
S [1705] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1706] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump >>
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
P [1706] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump >>
S [1707] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1708] << HALT() and RATE_OUT() >>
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
P [1708] << HALT() and RATE_OUT() >>
S [1709] send infusion_flow_rate.itm via infusion_flow_rate
Q [1710] << HALT() >>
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
P [1710] << HALT() >>
S [1711] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1712] << HALT() and MODE_OUT() >>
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
P [1712] << HALT() and MODE_OUT() >>
S [1713] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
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
P [553] << PRIME_RATE()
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
S [1723] accept AadlEvent via stop_pumping_completely
Q [1724] << PRIME_RATE() and stop_pumping_completely@now >>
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
P [1724] << PRIME_RATE() and stop_pumping_completely@now >>
S [1725] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1726] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump >>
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
P [1726] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump >>
S [1727] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1728] << HALT() and RATE_OUT() >>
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
P [1728] << HALT() and RATE_OUT() >>
S [1729] send infusion_flow_rate.itm via infusion_flow_rate
Q [1730] << HALT() >>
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
P [1730] << HALT() >>
S [1731] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1732] << HALT() and MODE_OUT() >>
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
P [1732] << HALT() and MODE_OUT() >>
S [1733] send Pumping_Mode.itm via Pumping_Mode
Q [551] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end PCA_1.Rate_Controller.i
