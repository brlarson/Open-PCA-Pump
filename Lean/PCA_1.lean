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
P [469] << RxOKAY() >>
S [468] ->
Q [511] << ((realOf(I[[patient_bolus_rate::itm::value,now]]) <= 0)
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
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))))
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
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
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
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

/-! ### Rate_Controller.i::rxo.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for rxo

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::rxo
By: reduce succession
P [500] << (begin_infusion@now and (exists v~Item that
                                      v in I[[begin_infusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(WaitForRx) ., now are
                  not (begin_infusion@u and (exists v~Item that
                                               v in
                                                  I[[begin_infusion::incomingBuffer::elements,u]])))
                                                   >>
S [505] accept AadlEvent via begin_infusion
Q [506] << begin_infusion@now >>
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
P [506] << begin_infusion@now >>
S [507] ->
Q [469] << RxOKAY() >>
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
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))))
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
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
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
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
P [469] << RxOKAY()
           and ((realOf(I[[patient_bolus_rate::itm::value,now]]) > 0)
               and (realOf(I[[square_bolus_rate::itm::value,now]]) > 0)) >>
S [523] assign pb_duration := vtbi.itm.value / patient_bolus_rate.itm.value
Q [524] << RxOKAY() and PB_DURATION_A() and realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) > 0
               >>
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
P [524] << RxOKAY() and PB_DURATION_A() and realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) > 0
               >>
S [526] assign square_duration := vtbi.itm.value / square_bolus_rate.itm.value
Q [527] << RxOKAY() and PB_DURATION_A() and SQUARE_DURATION_A() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pbrok.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Rate_Controller.i: <<Q2>> -> <<Q>> in sequential composition for pbrok

`P implies Q` at every instant `now`.

```
From: Rate_Controller.i::pbrok
By: reduce succession
P [527] << RxOKAY() and PB_DURATION_A() and SQUARE_DURATION_A() >>
S [529] ->
Q [471] << RxOKAY() and DURATIONS() >>
``` -/
theorem «pbrok.3» (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pbrok_3 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true and not
      (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t)
      and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and ((I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,x]] = true
      and not (exists t~Instant that seconds(x) - realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Rate_Controller::la,now]] =
      I[[iPCA_Assertions::LAST_ACTION_A,now]]) and (begin_infusion@now
      implies ((I[[iPCA_Assertions::RxOKAY,now]] = true))) and (patient_request_not_too_soon@now
      implies (PATIENT_REQUEST_NOT_TOO_SOON(now))) and (at_max_drug_per_hour@now
      implies ((((sumof i~Nat in 1 .. valNat(I[[iPCA_Properties::Samples_Per_Hour,now]]) that
      (realOf(I[[iPCA_Assertions::INFUSION_RATE,now]]))^(-i))) >= realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))))
      and (I[[Rate_Controller::PATIENT_BOLUS_RATE,now]] = I[[patient_bolus_rate::itm::value,now]])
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
      and (realOf(I[[iPCA_Properties::Prime_Rate,now]]) = (1 / 6000000))
      and (realOf(I[[iPCA_Properties::KVO_Rate,now]]) = (1 / 3600000000)))
    implies
    (((I[[iPCA_Assertions::RxOKAY,now]] = true) and (realOf(I[[Rate_Controller::pb_duration,now]]) =
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]])))
    implies
    ((I[[iPCA_Assertions::RxOKAY,now]] = true) and ((realOf(I[[Rate_Controller::pb_duration,now]]) =
      realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) / realOf(I[[Rate_Controller::PATIENT_BOLUS_RATE,now]]))
      and (realOf(I[[Rate_Controller::square_duration,now]]) = realOf(I[[Rate_Controller::PRESCRIBED_VTBI,now]]) /
      realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition (or rfl, la's new value)
  unfold_projs at *
  tauto

/-! ### Rate_Controller.i::rxpri.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for rxpri

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::rxpri
By: reduce succession
P [471] << (RxOKAY() and DURATIONS())
           and (begin_priming@now and (exists v~Item that
                                         v in I[[begin_priming::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(RxApproved) ., now are
                  not (begin_priming@u and (exists v~Item that
                                              v in I[[begin_priming::incomingBuffer::elements,u]])))
                                                  >>
S [538] accept AadlEvent via begin_priming
Q [539] << RxOKAY() and DURATIONS() and begin_priming@now >>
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
P [539] << RxOKAY() and DURATIONS() and begin_priming@now >>
S [540] assign la := iPCA_Types::LastAction::StartPriming
Q [541] << begin_priming@now and RxOKAY() and I[[Rate_Controller::la,now]] =
               LastAction::StartPriming and DURATIONS() >>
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
P [541] << begin_priming@now and RxOKAY() and I[[Rate_Controller::la,now]] =
               LastAction::StartPriming and DURATIONS() >>
S [543] assign infusion_flow_rate.itm.value := iPCA_Properties::Prime_Rate
Q [544] << RxOKAY() and DURATIONS() and PRIME_RATE() and RATE_OUT() >>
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
P [544] << RxOKAY() and DURATIONS() and PRIME_RATE() and RATE_OUT() >>
S [545] send infusion_flow_rate.itm via infusion_flow_rate
Q [546] << RxOKAY() and DURATIONS() and PRIME_RATE() >>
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
P [546] << RxOKAY() and DURATIONS() and PRIME_RATE() >>
S [547] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming
Q [548] << RxOKAY() and DURATIONS() and PRIME_RATE() and MODE_OUT() >>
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
P [548] << RxOKAY() and DURATIONS() and PRIME_RATE() and MODE_OUT() >>
S [549] send Pumping_Mode.itm via Pumping_Mode
Q [473] << PRIME_RATE() and DURATIONS() >>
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
P [473] << (PRIME_RATE() and DURATIONS())
           and (end_priming@now and (exists v~Item that
                                       v in I[[end_priming::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(Priming) ., now are
                  not ((end_priming@u and (exists v~Item that
                                             v in I[[end_priming::incomingBuffer::elements,u]]))
                                                 or TimedOut({begin_priming},6.0,u))) >>
S [559] accept AadlEvent via end_priming
Q [560] << PRIME_RATE() and DURATIONS() and end_priming@now >>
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
P [560] << PRIME_RATE() and DURATIONS() and end_priming@now >>
S [562] assign la := iPCA_Types::LastAction::EndPriming
Q [563] << DURATIONS() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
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
P [563] << DURATIONS() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
S [565] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [566] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [566] << HALT() and DURATIONS() and RATE_OUT() >>
S [567] send infusion_flow_rate.itm via infusion_flow_rate
Q [568] << HALT() and DURATIONS() >>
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
P [568] << HALT() and DURATIONS() >>
S [569] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [570] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [570] << HALT() and DURATIONS() and MODE_OUT() >>
S [571] send Pumping_Mode.itm via Pumping_Mode
Q [475] << HALT() and DURATIONS() >>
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
P [473] << (PRIME_RATE() and DURATIONS())
           and TimedOut({begin_priming},6.0,now)
           and (forall u~Instant in birth(Priming) ., now are
                  not ((end_priming@u and (exists v~Item that
                                             v in I[[end_priming::incomingBuffer::elements,u]]))
                                                 or TimedOut({begin_priming},6.0,u))) >>
S [581] assign la := iPCA_Types::LastAction::EndPriming
Q [582] << DURATIONS() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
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
P [582] << DURATIONS() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
S [584] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [585] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [585] << HALT() and DURATIONS() and RATE_OUT() >>
S [586] send infusion_flow_rate.itm via infusion_flow_rate
Q [587] << HALT() and DURATIONS() >>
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
P [587] << HALT() and DURATIONS() >>
S [588] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [589] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [589] << HALT() and DURATIONS() and MODE_OUT() >>
S [590] send Pumping_Mode.itm via Pumping_Mode
Q [475] << HALT() and DURATIONS() >>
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
P [475] << (HALT() and DURATIONS())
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
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                                 >>
S [600] accept AadlEvent via begin_priming
Q [601] << HALT() and DURATIONS() and begin_priming@now >>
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
P [601] << HALT() and DURATIONS() and begin_priming@now >>
S [602] assign la := iPCA_Types::LastAction::StartPriming
Q [603] << begin_priming@now and DURATIONS() and I[[Rate_Controller::la,now]] =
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
P [603] << begin_priming@now and DURATIONS() and I[[Rate_Controller::la,now]] =
               LastAction::StartPriming >>
S [605] assign infusion_flow_rate.itm.value := iPCA_Properties::Prime_Rate
Q [606] << PRIME_RATE() and DURATIONS() and RATE_OUT() >>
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
P [606] << PRIME_RATE() and DURATIONS() and RATE_OUT() >>
S [607] send infusion_flow_rate.itm via infusion_flow_rate
Q [608] << PRIME_RATE() and DURATIONS() >>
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
P [608] << PRIME_RATE() and DURATIONS() >>
S [609] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming
Q [610] << PRIME_RATE() and DURATIONS() and MODE_OUT() >>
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
P [610] << PRIME_RATE() and DURATIONS() and MODE_OUT() >>
S [611] send Pumping_Mode.itm via Pumping_Mode
Q [473] << PRIME_RATE() and DURATIONS() >>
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
P [475] << (HALT() and DURATIONS())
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
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                                 >>
S [621] accept AadlEvent via begin_infusion
Q [622] << HALT() and DURATIONS() and begin_infusion@now >>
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
P [622] << HALT() and DURATIONS() and begin_infusion@now >>
S [623] assign la := iPCA_Types::LastAction::StartButton
Q [624] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY() and DURATIONS() >>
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
P [624] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY() and DURATIONS() >>
S [626] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [627] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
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
P [627] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
S [628] send infusion_flow_rate.itm via infusion_flow_rate
Q [629] << BASAL_RATE_A() and DURATIONS() >>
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
P [629] << BASAL_RATE_A() and DURATIONS() >>
S [630] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal
Q [631] << BASAL_RATE_A() and DURATIONS() and MODE_OUT() >>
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
P [631] << BASAL_RATE_A() and DURATIONS() and MODE_OUT() >>
S [632] send Pumping_Mode.itm via Pumping_Mode
Q [477] << BASAL_RATE_A() and DURATIONS() >>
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
P [477] << (BASAL_RATE_A() and DURATIONS())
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (halt_infusion@u
                                                                    and (exists v~Item that
                                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                              or
                                                                              (network_KVO_rate@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                        >>
S [642] accept AadlEvent via patient_request_not_too_soon
Q [643] << BASAL_RATE_A() and DURATIONS() and patient_request_not_too_soon@now >>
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
P [643] << BASAL_RATE_A() and DURATIONS() and patient_request_not_too_soon@now >>
S [645] assign la := iPCA_Types::LastAction::PatientButton
Q [646] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and DURATIONS() >>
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
P [646] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and DURATIONS() >>
S [648] assign infusion_flow_rate.itm.value := patient_bolus_rate.itm.value
Q [649] << PB_RATE() and DURATIONS() and RATE_OUT() >>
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
P [649] << PB_RATE() and DURATIONS() and RATE_OUT() >>
S [650] send infusion_flow_rate.itm via infusion_flow_rate
Q [651] << PB_RATE() and DURATIONS() >>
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
P [651] << PB_RATE() and DURATIONS() >>
S [652] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Patient_Bolus
Q [653] << PB_RATE() and DURATIONS() and MODE_OUT() >>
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
P [653] << PB_RATE() and DURATIONS() and MODE_OUT() >>
S [654] send Pumping_Mode.itm via Pumping_Mode
Q [479] << PB_RATE() and DURATIONS() >>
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
P [479] << (PB_RATE() and DURATIONS())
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
S [664] assign la := iPCA_Types::LastAction::ResumeBasal
Q [665] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and DURATIONS() >>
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
P [665] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and DURATIONS() >>
S [667] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [668] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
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
P [668] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
S [669] send infusion_flow_rate.itm via infusion_flow_rate
Q [670] << BASAL_RATE_A() and DURATIONS() >>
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
P [670] << BASAL_RATE_A() and DURATIONS() >>
S [671] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal
Q [672] << BASAL_RATE_A() and DURATIONS() and MODE_OUT() >>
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
P [672] << BASAL_RATE_A() and DURATIONS() and MODE_OUT() >>
S [673] send Pumping_Mode.itm via Pumping_Mode
Q [477] << BASAL_RATE_A() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::vtbi_delivered.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_bolus.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for square_bolus

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_bolus
By: reduce succession
P [477] << (BASAL_RATE_A() and DURATIONS())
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (halt_infusion@u
                                                                    and (exists v~Item that
                                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                              or
                                                                              (network_KVO_rate@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                        >>
S [683] accept AadlEvent via cp_clinician_request_bolus
Q [684] << BASAL_RATE_A() and DURATIONS() and cp_clinician_request_bolus@now >>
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
P [684] << BASAL_RATE_A() and DURATIONS() and cp_clinician_request_bolus@now >>
S [686] assign la := iPCA_Types::LastAction::StartSquareBolus
Q [687] << I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus and DURATIONS() >>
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
P [687] << I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus and DURATIONS() >>
S [689] assign infusion_flow_rate.itm.value := square_bolus_rate.itm.value
Q [690] << CCB_RATE() and DURATIONS() and RATE_OUT() >>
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
P [690] << CCB_RATE() and DURATIONS() and RATE_OUT() >>
S [691] send infusion_flow_rate.itm via infusion_flow_rate
Q [692] << CCB_RATE() and DURATIONS() >>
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
P [692] << CCB_RATE() and DURATIONS() >>
S [693] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Clinician_Bolus
Q [694] << CCB_RATE() and DURATIONS() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_bolus.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_bolus.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for square_bolus

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_bolus
By: reduce succession
P [694] << CCB_RATE() and DURATIONS() and MODE_OUT() >>
S [695] send Pumping_Mode.itm via Pumping_Mode
Q [481] << CCB_RATE() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_bolus.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_delivered.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for square_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_delivered
By: reduce succession
P [481] << (CCB_RATE() and DURATIONS())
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
S [705] assign la := iPCA_Types::LastAction::ResumeBasal
Q [706] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and DURATIONS() >>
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
P [706] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and DURATIONS() >>
S [708] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [709] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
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
P [709] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
S [710] send infusion_flow_rate.itm via infusion_flow_rate
Q [711] << BASAL_RATE_A() and DURATIONS() >>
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
P [711] << BASAL_RATE_A() and DURATIONS() >>
S [712] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal
Q [713] << BASAL_RATE_A() and DURATIONS() and MODE_OUT() >>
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
P [713] << BASAL_RATE_A() and DURATIONS() and MODE_OUT() >>
S [714] send Pumping_Mode.itm via Pumping_Mode
Q [477] << BASAL_RATE_A() and DURATIONS() >>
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
P [481] << (CCB_RATE() and DURATIONS())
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
S [724] accept AadlEvent via patient_request_not_too_soon
Q [725] << CCB_RATE() and DURATIONS() and patient_request_not_too_soon@now >>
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
P [725] << CCB_RATE() and DURATIONS() and patient_request_not_too_soon@now >>
S [727] assign la := iPCA_Types::LastAction::PatientButton
Q [728] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and DURATIONS() >>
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
P [728] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and DURATIONS() >>
S [730] assign infusion_flow_rate.itm.value := patient_bolus_rate.itm.value
Q [731] << PB_RATE() and DURATIONS() and RATE_OUT() >>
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
P [731] << PB_RATE() and DURATIONS() and RATE_OUT() >>
S [732] send infusion_flow_rate.itm via infusion_flow_rate
Q [733] << PB_RATE() and DURATIONS() >>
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
P [733] << PB_RATE() and DURATIONS() >>
S [734] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Patient_Bolus
Q [735] << PB_RATE() and DURATIONS() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square.6

Rate_Controller.i: <<Q5>> S6 <<Q>> in sequential composition for pb_square

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square
By: reduce succession
P [735] << PB_RATE() and DURATIONS() and MODE_OUT() >>
S [736] send Pumping_Mode.itm via Pumping_Mode
Q [483] << PB_RATE() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square_delivered.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for pb_square_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square_delivered
By: reduce succession
P [483] << (PB_RATE() and DURATIONS())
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
S [746] assign la := iPCA_Types::LastAction::ResumeSquareBolus
Q [747] << I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus and DURATIONS() >>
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
P [747] << I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus and DURATIONS() >>
S [749] assign infusion_flow_rate.itm.value := square_bolus_rate.itm.value
Q [750] << CCB_RATE() and DURATIONS() and RATE_OUT() >>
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
P [750] << CCB_RATE() and DURATIONS() and RATE_OUT() >>
S [751] send infusion_flow_rate.itm via infusion_flow_rate
Q [752] << CCB_RATE() and DURATIONS() >>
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
P [752] << CCB_RATE() and DURATIONS() >>
S [753] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Clinician_Bolus
Q [754] << CCB_RATE() and DURATIONS() and MODE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square_delivered.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square_delivered.5

Rate_Controller.i: <<Q4>> S5 <<Q>> in sequential composition for pb_square_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square_delivered
By: reduce succession
P [754] << CCB_RATE() and DURATIONS() and MODE_OUT() >>
S [755] send Pumping_Mode.itm via Pumping_Mode
Q [481] << CCB_RATE() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square_delivered.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_ButtonDuringSquare_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure
By: reduce succession
P [483] << (PB_RATE() and DURATIONS())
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
S [765] accept AadlEvent via hw_detected_failure
Q [766] << PB_RATE() and DURATIONS() and hw_detected_failure@now >>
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
P [766] << PB_RATE() and DURATIONS() and hw_detected_failure@now >>
S [768] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [769] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [769] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [771] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [772] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [772] << HALT() and DURATIONS() and RATE_OUT() >>
S [773] send infusion_flow_rate.itm via infusion_flow_rate
Q [774] << HALT() and DURATIONS() >>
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
P [774] << HALT() and DURATIONS() >>
S [775] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [776] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [776] << HALT() and DURATIONS() and MODE_OUT() >>
S [777] send Pumping_Mode.itm via Pumping_Mode
Q [489] << HALT() >>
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
P [483] << (PB_RATE() and DURATIONS())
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
S [787] accept AadlEvent via stop_pumping_completely
Q [788] << PB_RATE() and DURATIONS() and stop_pumping_completely@now >>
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
P [788] << PB_RATE() and DURATIONS() and stop_pumping_completely@now >>
S [790] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [791] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [791] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [793] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [794] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [794] << HALT() and DURATIONS() and RATE_OUT() >>
S [795] send infusion_flow_rate.itm via infusion_flow_rate
Q [796] << HALT() and DURATIONS() >>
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
P [796] << HALT() and DURATIONS() >>
S [797] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [798] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [798] << HALT() and DURATIONS() and MODE_OUT() >>
S [799] send Pumping_Mode.itm via Pumping_Mode
Q [489] << HALT() >>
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
P [481] << (CCB_RATE() and DURATIONS())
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
S [809] accept AadlEvent via hw_detected_failure
Q [810] << CCB_RATE() and DURATIONS() and hw_detected_failure@now >>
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
P [810] << CCB_RATE() and DURATIONS() and hw_detected_failure@now >>
S [812] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [813] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [813] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [815] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [816] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [816] << HALT() and DURATIONS() and RATE_OUT() >>
S [817] send infusion_flow_rate.itm via infusion_flow_rate
Q [818] << HALT() and DURATIONS() >>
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
P [818] << HALT() and DURATIONS() >>
S [819] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [820] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [820] << HALT() and DURATIONS() and MODE_OUT() >>
S [821] send Pumping_Mode.itm via Pumping_Mode
Q [489] << HALT() >>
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
P [481] << (CCB_RATE() and DURATIONS())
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
S [831] accept AadlEvent via stop_pumping_completely
Q [832] << CCB_RATE() and DURATIONS() and stop_pumping_completely@now >>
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
P [832] << CCB_RATE() and DURATIONS() and stop_pumping_completely@now >>
S [834] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [835] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [835] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [837] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [838] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [838] << HALT() and DURATIONS() and RATE_OUT() >>
S [839] send infusion_flow_rate.itm via infusion_flow_rate
Q [840] << HALT() and DURATIONS() >>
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
P [840] << HALT() and DURATIONS() >>
S [841] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [842] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [842] << HALT() and DURATIONS() and MODE_OUT() >>
S [843] send Pumping_Mode.itm via Pumping_Mode
Q [489] << HALT() >>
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
P [477] << (BASAL_RATE_A() and DURATIONS())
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (halt_infusion@u
                                                                    and (exists v~Item that
                                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                              or
                                                                              (network_KVO_rate@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                        >>
S [853] accept AadlEvent via hw_detected_failure
Q [854] << BASAL_RATE_A() and DURATIONS() and hw_detected_failure@now >>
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
P [854] << BASAL_RATE_A() and DURATIONS() and hw_detected_failure@now >>
S [856] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [857] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [857] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [859] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [860] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [860] << HALT() and DURATIONS() and RATE_OUT() >>
S [861] send infusion_flow_rate.itm via infusion_flow_rate
Q [862] << HALT() and DURATIONS() >>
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
P [862] << HALT() and DURATIONS() >>
S [863] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [864] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [864] << HALT() and DURATIONS() and MODE_OUT() >>
S [865] send Pumping_Mode.itm via Pumping_Mode
Q [489] << HALT() >>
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
P [477] << (BASAL_RATE_A() and DURATIONS())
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (halt_infusion@u
                                                                    and (exists v~Item that
                                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                              or
                                                                              (network_KVO_rate@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                        >>
S [875] accept AadlEvent via stop_pumping_completely
Q [876] << BASAL_RATE_A() and DURATIONS() and stop_pumping_completely@now >>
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
P [876] << BASAL_RATE_A() and DURATIONS() and stop_pumping_completely@now >>
S [878] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [879] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [879] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [881] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [882] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [882] << HALT() and DURATIONS() and RATE_OUT() >>
S [883] send infusion_flow_rate.itm via infusion_flow_rate
Q [884] << HALT() and DURATIONS() >>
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
P [884] << HALT() and DURATIONS() >>
S [885] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [886] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [886] << HALT() and DURATIONS() and MODE_OUT() >>
S [887] send Pumping_Mode.itm via Pumping_Mode
Q [489] << HALT() >>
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
P [479] << (PB_RATE() and DURATIONS())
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
S [897] accept AadlEvent via hw_detected_failure
Q [898] << PB_RATE() and DURATIONS() and hw_detected_failure@now >>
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
P [898] << PB_RATE() and DURATIONS() and hw_detected_failure@now >>
S [900] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [901] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [901] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [903] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [904] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [904] << HALT() and DURATIONS() and RATE_OUT() >>
S [905] send infusion_flow_rate.itm via infusion_flow_rate
Q [906] << HALT() and DURATIONS() >>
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
P [906] << HALT() and DURATIONS() >>
S [907] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [908] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [908] << HALT() and DURATIONS() and MODE_OUT() >>
S [909] send Pumping_Mode.itm via Pumping_Mode
Q [489] << HALT() >>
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
P [479] << (PB_RATE() and DURATIONS())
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
S [919] accept AadlEvent via stop_pumping_completely
Q [920] << PB_RATE() and DURATIONS() and stop_pumping_completely@now >>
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
P [920] << PB_RATE() and DURATIONS() and stop_pumping_completely@now >>
S [922] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [923] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [923] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [925] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [926] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [926] << HALT() and DURATIONS() and RATE_OUT() >>
S [927] send infusion_flow_rate.itm via infusion_flow_rate
Q [928] << HALT() and DURATIONS() >>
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
P [928] << HALT() and DURATIONS() >>
S [929] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [930] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [930] << HALT() and DURATIONS() and MODE_OUT() >>
S [931] send Pumping_Mode.itm via Pumping_Mode
Q [489] << HALT() >>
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
P [483] << (PB_RATE() and DURATIONS())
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
S [941] accept AadlEvent via pump_at_KVO_rate
Q [942] << PB_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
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
P [942] << PB_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
S [944] assign la := iPCA_Types::LastAction::KVOalarm
Q [945] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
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
P [945] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
S [947] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [948] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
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
P [948] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [949] send infusion_flow_rate.itm via infusion_flow_rate
Q [950] << KVO_RATE() and DURATIONS() >>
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
P [950] << KVO_RATE() and DURATIONS() >>
S [951] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [952] << KVO_RATE() and DURATIONS() and MODE_OUT() >>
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
P [952] << KVO_RATE() and DURATIONS() and MODE_OUT() >>
S [953] send Pumping_Mode.itm via Pumping_Mode
Q [485] << KVO_RATE() and DURATIONS() >>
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
P [481] << (CCB_RATE() and DURATIONS())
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
S [963] accept AadlEvent via pump_at_KVO_rate
Q [964] << CCB_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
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
P [964] << CCB_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
S [966] assign la := iPCA_Types::LastAction::KVOalarm
Q [967] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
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
P [967] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
S [969] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [970] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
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
P [970] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [971] send infusion_flow_rate.itm via infusion_flow_rate
Q [972] << KVO_RATE() and DURATIONS() >>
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
P [972] << KVO_RATE() and DURATIONS() >>
S [973] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [974] << KVO_RATE() and DURATIONS() and MODE_OUT() >>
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
P [974] << KVO_RATE() and DURATIONS() and MODE_OUT() >>
S [975] send Pumping_Mode.itm via Pumping_Mode
Q [485] << KVO_RATE() and DURATIONS() >>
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
P [477] << (BASAL_RATE_A() and DURATIONS())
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (halt_infusion@u
                                                                    and (exists v~Item that
                                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                              or
                                                                              (network_KVO_rate@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                        >>
S [985] accept AadlEvent via pump_at_KVO_rate
Q [986] << BASAL_RATE_A() and DURATIONS() and pump_at_KVO_rate@now >>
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
P [986] << BASAL_RATE_A() and DURATIONS() and pump_at_KVO_rate@now >>
S [988] assign la := iPCA_Types::LastAction::KVOalarm
Q [989] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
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
P [989] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
S [991] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [992] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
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
P [992] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [993] send infusion_flow_rate.itm via infusion_flow_rate
Q [994] << KVO_RATE() and DURATIONS() >>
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
P [994] << KVO_RATE() and DURATIONS() >>
S [995] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [996] << KVO_RATE() and DURATIONS() and MODE_OUT() >>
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
P [996] << KVO_RATE() and DURATIONS() and MODE_OUT() >>
S [997] send Pumping_Mode.itm via Pumping_Mode
Q [485] << KVO_RATE() and DURATIONS() >>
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
P [479] << (PB_RATE() and DURATIONS())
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
S [1007] accept AadlEvent via pump_at_KVO_rate
Q [1008] << PB_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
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
P [1008] << PB_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
S [1010] assign la := iPCA_Types::LastAction::KVOalarm
Q [1011] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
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
P [1011] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
S [1013] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1014] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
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
P [1014] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [1015] send infusion_flow_rate.itm via infusion_flow_rate
Q [1016] << KVO_RATE() and DURATIONS() >>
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
P [1016] << KVO_RATE() and DURATIONS() >>
S [1017] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1018] << KVO_RATE() and DURATIONS() and MODE_OUT() >>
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
P [1018] << KVO_RATE() and DURATIONS() and MODE_OUT() >>
S [1019] send Pumping_Mode.itm via Pumping_Mode
Q [485] << KVO_RATE() and DURATIONS() >>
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
P [477] << (BASAL_RATE_A() and DURATIONS())
           and (halt_infusion@now and (exists v~Item that
                                         v in I[[halt_infusion::incomingBuffer::elements,now]]))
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (halt_infusion@u
                                                                    and (exists v~Item that
                                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                              or
                                                                              (network_KVO_rate@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                        >>
S [1029] accept AadlEvent via halt_infusion
Q [1030] << BASAL_RATE_A() and DURATIONS() and halt_infusion@now >>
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
P [1030] << BASAL_RATE_A() and DURATIONS() and halt_infusion@now >>
S [1032] assign la := iPCA_Types::LastAction::StopButton
Q [1033] << I[[Rate_Controller::la,now]] = LastAction::StopButton and DURATIONS() >>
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
P [1033] << I[[Rate_Controller::la,now]] = LastAction::StopButton and DURATIONS() >>
S [1035] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1036] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [1036] << HALT() and DURATIONS() and RATE_OUT() >>
S [1037] send infusion_flow_rate.itm via infusion_flow_rate
Q [1038] << HALT() and DURATIONS() >>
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
P [1038] << HALT() and DURATIONS() >>
S [1039] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1040] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [1040] << HALT() and DURATIONS() and MODE_OUT() >>
S [1041] send Pumping_Mode.itm via Pumping_Mode
Q [475] << HALT() and DURATIONS() >>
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
P [479] << (PB_RATE() and DURATIONS())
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
S [1051] accept AadlEvent via halt_infusion
Q [1052] << PB_RATE() and DURATIONS() and halt_infusion@now >>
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
P [1052] << PB_RATE() and DURATIONS() and halt_infusion@now >>
S [1054] assign la := iPCA_Types::LastAction::StopButton
Q [1055] << I[[Rate_Controller::la,now]] = LastAction::StopButton and DURATIONS() >>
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
P [1055] << I[[Rate_Controller::la,now]] = LastAction::StopButton and DURATIONS() >>
S [1057] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1058] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [1058] << HALT() and DURATIONS() and RATE_OUT() >>
S [1059] send infusion_flow_rate.itm via infusion_flow_rate
Q [1060] << HALT() and DURATIONS() >>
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
P [1060] << HALT() and DURATIONS() >>
S [1061] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1062] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [1062] << HALT() and DURATIONS() and MODE_OUT() >>
S [1063] send Pumping_Mode.itm via Pumping_Mode
Q [475] << HALT() and DURATIONS() >>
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
P [481] << (CCB_RATE() and DURATIONS())
           and (halt_infusion@now and (exists v~Item that
                                         v in I[[halt_infusion::incomingBuffer::elements,now]]))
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
S [1073] accept AadlEvent via halt_infusion
Q [1074] << CCB_RATE() and DURATIONS() and halt_infusion@now >>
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
P [1074] << CCB_RATE() and DURATIONS() and halt_infusion@now >>
S [1076] assign la := iPCA_Types::LastAction::StopButton
Q [1077] << I[[Rate_Controller::la,now]] = LastAction::StopButton and DURATIONS() >>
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
P [1077] << I[[Rate_Controller::la,now]] = LastAction::StopButton and DURATIONS() >>
S [1079] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1080] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [1080] << HALT() and DURATIONS() and RATE_OUT() >>
S [1081] send infusion_flow_rate.itm via infusion_flow_rate
Q [1082] << HALT() and DURATIONS() >>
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
P [1082] << HALT() and DURATIONS() >>
S [1083] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1084] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [1084] << HALT() and DURATIONS() and MODE_OUT() >>
S [1085] send Pumping_Mode.itm via Pumping_Mode
Q [475] << HALT() and DURATIONS() >>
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
P [483] << (PB_RATE() and DURATIONS())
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
S [1095] accept AadlEvent via halt_infusion
Q [1096] << PB_RATE() and DURATIONS() and halt_infusion@now >>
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
P [1096] << PB_RATE() and DURATIONS() and halt_infusion@now >>
S [1098] assign la := iPCA_Types::LastAction::StopButton
Q [1099] << I[[Rate_Controller::la,now]] = LastAction::StopButton and DURATIONS() >>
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
P [1099] << I[[Rate_Controller::la,now]] = LastAction::StopButton and DURATIONS() >>
S [1101] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1102] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [1102] << HALT() and DURATIONS() and RATE_OUT() >>
S [1103] send infusion_flow_rate.itm via infusion_flow_rate
Q [1104] << HALT() and DURATIONS() >>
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
P [1104] << HALT() and DURATIONS() >>
S [1105] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1106] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [1106] << HALT() and DURATIONS() and MODE_OUT() >>
S [1107] send Pumping_Mode.itm via Pumping_Mode
Q [475] << HALT() and DURATIONS() >>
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
P [485] << (KVO_RATE() and DURATIONS())
           and (halt_infusion@now and (exists v~Item that
                                         v in I[[halt_infusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpKVORate) ., now are
                  not (halt_infusion@u and (exists v~Item that
                                              v in I[[halt_infusion::incomingBuffer::elements,u]])))
                                                  >>
S [1117] accept AadlEvent via halt_infusion
Q [1118] << KVO_RATE() and DURATIONS() and halt_infusion@now >>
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
P [1118] << KVO_RATE() and DURATIONS() and halt_infusion@now >>
S [1120] assign la := iPCA_Types::LastAction::StopButton
Q [1121] << I[[Rate_Controller::la,now]] = LastAction::StopButton and DURATIONS() >>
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
P [1121] << I[[Rate_Controller::la,now]] = LastAction::StopButton and DURATIONS() >>
S [1123] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1124] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [1124] << HALT() and DURATIONS() and RATE_OUT() >>
S [1125] send infusion_flow_rate.itm via infusion_flow_rate
Q [1126] << HALT() and DURATIONS() >>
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
P [1126] << HALT() and DURATIONS() >>
S [1127] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1128] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [1128] << HALT() and DURATIONS() and MODE_OUT() >>
S [1129] send Pumping_Mode.itm via Pumping_Mode
Q [489] << HALT() >>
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
P [475] << (HALT() and DURATIONS())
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
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                                 >>
S [1139] accept AadlEvent via hw_detected_failure
Q [1140] << HALT() and DURATIONS() and hw_detected_failure@now >>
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
P [1140] << HALT() and DURATIONS() and hw_detected_failure@now >>
S [1142] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1143] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [1143] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [1145] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1146] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [1146] << HALT() and DURATIONS() and RATE_OUT() >>
S [1147] send infusion_flow_rate.itm via infusion_flow_rate
Q [1148] << HALT() and DURATIONS() >>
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
P [1148] << HALT() and DURATIONS() >>
S [1149] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1150] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [1150] << HALT() and DURATIONS() and MODE_OUT() >>
S [1151] send Pumping_Mode.itm via Pumping_Mode
Q [489] << HALT() >>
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
P [475] << (HALT() and DURATIONS())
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
                                        I[[stop_pumping_completely::incomingBuffer::elements,u]]))))
                                                                                 >>
S [1161] accept AadlEvent via stop_pumping_completely
Q [1162] << HALT() and DURATIONS() and stop_pumping_completely@now >>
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
P [1162] << HALT() and DURATIONS() and stop_pumping_completely@now >>
S [1164] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1165] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [1165] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [1167] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1168] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [1168] << HALT() and DURATIONS() and RATE_OUT() >>
S [1169] send infusion_flow_rate.itm via infusion_flow_rate
Q [1170] << HALT() and DURATIONS() >>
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
P [1170] << HALT() and DURATIONS() >>
S [1171] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1172] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [1172] << HALT() and DURATIONS() and MODE_OUT() >>
S [1173] send Pumping_Mode.itm via Pumping_Mode
Q [489] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpBasalRate.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for network_kvo_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::network_kvo_PumpBasalRate
By: reduce succession
P [477] << (BASAL_RATE_A() and DURATIONS())
           and (network_KVO_rate@now and (exists v~Item that
                                            v in
                                               I[[network_KVO_rate::incomingBuffer::elements,now]]))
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
                                                 I[[pump_at_KVO_rate::incomingBuffer::elements,u]]))
                                                                    or
                                                                    (halt_infusion@u
                                                                    and (exists v~Item that
                                                                          v in
                                                    I[[halt_infusion::incomingBuffer::elements,u]]))
                                                                              or
                                                                              (network_KVO_rate@u
                                                                              and
                                                                              (exists v~Item that
                                                                                    v in
                                               I[[network_KVO_rate::incomingBuffer::elements,u]]))))
                                                                                        >>
S [1183] accept AadlEvent via network_KVO_rate
Q [1184] << BASAL_RATE_A() and DURATIONS() and network_KVO_rate@now >>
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
P [1184] << BASAL_RATE_A() and DURATIONS() and network_KVO_rate@now >>
S [1186] assign la := iPCA_Types::LastAction::KVOcommand
Q [1187] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and DURATIONS() >>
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
P [1187] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and DURATIONS() >>
S [1189] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1190] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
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
P [1190] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [1191] send infusion_flow_rate.itm via infusion_flow_rate
Q [1192] << KVO_RATE() and DURATIONS() >>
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
P [1192] << KVO_RATE() and DURATIONS() >>
S [1193] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1194] << KVO_RATE() and DURATIONS() and MODE_OUT() >>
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
P [1194] << KVO_RATE() and DURATIONS() and MODE_OUT() >>
S [1195] send Pumping_Mode.itm via Pumping_Mode
Q [487] << KVO_RATE() and DURATIONS() >>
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
P [479] << (PB_RATE() and DURATIONS())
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
S [1205] accept AadlEvent via network_KVO_rate
Q [1206] << PB_RATE() and DURATIONS() and network_KVO_rate@now >>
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
P [1206] << PB_RATE() and DURATIONS() and network_KVO_rate@now >>
S [1208] assign la := iPCA_Types::LastAction::KVOcommand
Q [1209] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and DURATIONS() >>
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
P [1209] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and DURATIONS() >>
S [1211] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1212] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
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
P [1212] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [1213] send infusion_flow_rate.itm via infusion_flow_rate
Q [1214] << KVO_RATE() and DURATIONS() >>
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
P [1214] << KVO_RATE() and DURATIONS() >>
S [1215] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1216] << KVO_RATE() and DURATIONS() and MODE_OUT() >>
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
P [1216] << KVO_RATE() and DURATIONS() and MODE_OUT() >>
S [1217] send Pumping_Mode.itm via Pumping_Mode
Q [487] << KVO_RATE() and DURATIONS() >>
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
P [481] << (CCB_RATE() and DURATIONS())
           and (network_KVO_rate@now and (exists v~Item that
                                            v in
                                               I[[network_KVO_rate::incomingBuffer::elements,now]]))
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
S [1227] accept AadlEvent via network_KVO_rate
Q [1228] << CCB_RATE() and DURATIONS() and network_KVO_rate@now >>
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
P [1228] << CCB_RATE() and DURATIONS() and network_KVO_rate@now >>
S [1230] assign la := iPCA_Types::LastAction::KVOcommand
Q [1231] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and DURATIONS() >>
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
P [1231] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and DURATIONS() >>
S [1233] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1234] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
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
P [1234] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [1235] send infusion_flow_rate.itm via infusion_flow_rate
Q [1236] << KVO_RATE() and DURATIONS() >>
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
P [1236] << KVO_RATE() and DURATIONS() >>
S [1237] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1238] << KVO_RATE() and DURATIONS() and MODE_OUT() >>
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
P [1238] << KVO_RATE() and DURATIONS() and MODE_OUT() >>
S [1239] send Pumping_Mode.itm via Pumping_Mode
Q [487] << KVO_RATE() and DURATIONS() >>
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
P [483] << (PB_RATE() and DURATIONS())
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
S [1249] accept AadlEvent via network_KVO_rate
Q [1250] << PB_RATE() and DURATIONS() and network_KVO_rate@now >>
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
P [1250] << PB_RATE() and DURATIONS() and network_KVO_rate@now >>
S [1252] assign la := iPCA_Types::LastAction::KVOcommand
Q [1253] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and DURATIONS() >>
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
P [1253] << I[[Rate_Controller::la,now]] = LastAction::KVOcommand and DURATIONS() >>
S [1255] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1256] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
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
P [1256] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [1257] send infusion_flow_rate.itm via infusion_flow_rate
Q [1258] << KVO_RATE() and DURATIONS() >>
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
P [1258] << KVO_RATE() and DURATIONS() >>
S [1259] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1260] << KVO_RATE() and DURATIONS() and MODE_OUT() >>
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
P [1260] << KVO_RATE() and DURATIONS() and MODE_OUT() >>
S [1261] send Pumping_Mode.itm via Pumping_Mode
Q [487] << KVO_RATE() and DURATIONS() >>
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
P [487] << (KVO_RATE() and DURATIONS())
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
S [1271] accept AadlEvent via begin_infusion
Q [1272] << KVO_RATE() and DURATIONS() and begin_infusion@now >>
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
P [1272] << KVO_RATE() and DURATIONS() and begin_infusion@now >>
S [1273] assign la := iPCA_Types::LastAction::StartButton
Q [1274] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY() and DURATIONS() >>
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
P [1274] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY() and DURATIONS() >>
S [1276] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [1277] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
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
P [1277] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
S [1278] send infusion_flow_rate.itm via infusion_flow_rate
Q [1279] << BASAL_RATE_A() and DURATIONS() >>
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
P [1279] << BASAL_RATE_A() and DURATIONS() >>
S [1280] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal
Q [1281] << BASAL_RATE_A() and DURATIONS() and MODE_OUT() >>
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
P [1281] << BASAL_RATE_A() and DURATIONS() and MODE_OUT() >>
S [1282] send Pumping_Mode.itm via Pumping_Mode
Q [477] << BASAL_RATE_A() and DURATIONS() >>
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
P [487] << (KVO_RATE() and DURATIONS())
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
S [1292] accept AadlEvent via pump_at_KVO_rate
Q [1293] << KVO_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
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
P [1293] << KVO_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
S [1295] assign la := iPCA_Types::LastAction::KVOalarm
Q [1296] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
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
P [1296] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
S [1298] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate
Q [1299] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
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
P [1299] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [1300] send infusion_flow_rate.itm via infusion_flow_rate
Q [1301] << KVO_RATE() and DURATIONS() >>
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
P [1301] << KVO_RATE() and DURATIONS() >>
S [1302] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO
Q [1303] << KVO_RATE() and DURATIONS() and MODE_OUT() >>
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
P [1303] << KVO_RATE() and DURATIONS() and MODE_OUT() >>
S [1304] send Pumping_Mode.itm via Pumping_Mode
Q [485] << KVO_RATE() and DURATIONS() >>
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
P [487] << (KVO_RATE() and DURATIONS())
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
S [1314] accept AadlEvent via hw_detected_failure
Q [1315] << KVO_RATE() and DURATIONS() and hw_detected_failure@now >>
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
P [1315] << KVO_RATE() and DURATIONS() and hw_detected_failure@now >>
S [1317] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1318] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [1318] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [1320] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1321] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [1321] << HALT() and DURATIONS() and RATE_OUT() >>
S [1322] send infusion_flow_rate.itm via infusion_flow_rate
Q [1323] << HALT() and DURATIONS() >>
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
P [1323] << HALT() and DURATIONS() >>
S [1324] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1325] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [1325] << HALT() and DURATIONS() and MODE_OUT() >>
S [1326] send Pumping_Mode.itm via Pumping_Mode
Q [489] << HALT() >>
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
P [487] << (KVO_RATE() and DURATIONS())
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
S [1336] accept AadlEvent via stop_pumping_completely
Q [1337] << KVO_RATE() and DURATIONS() and stop_pumping_completely@now >>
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
P [1337] << KVO_RATE() and DURATIONS() and stop_pumping_completely@now >>
S [1339] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [1340] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [1340] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [1342] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1343] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [1343] << HALT() and DURATIONS() and RATE_OUT() >>
S [1344] send infusion_flow_rate.itm via infusion_flow_rate
Q [1345] << HALT() and DURATIONS() >>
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
P [1345] << HALT() and DURATIONS() >>
S [1346] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1347] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [1347] << HALT() and DURATIONS() and MODE_OUT() >>
S [1348] send Pumping_Mode.itm via Pumping_Mode
Q [489] << HALT() >>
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
P [487] << (KVO_RATE() and DURATIONS())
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
S [1358] accept AadlEvent via halt_infusion
Q [1359] << KVO_RATE() and DURATIONS() and halt_infusion@now >>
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
P [1359] << KVO_RATE() and DURATIONS() and halt_infusion@now >>
S [1361] assign la := iPCA_Types::LastAction::StopButton
Q [1362] << I[[Rate_Controller::la,now]] = LastAction::StopButton and DURATIONS() >>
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
P [1362] << I[[Rate_Controller::la,now]] = LastAction::StopButton and DURATIONS() >>
S [1364] assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h]
Q [1365] << HALT() and DURATIONS() and RATE_OUT() >>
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
P [1365] << HALT() and DURATIONS() and RATE_OUT() >>
S [1366] send infusion_flow_rate.itm via infusion_flow_rate
Q [1367] << HALT() and DURATIONS() >>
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
P [1367] << HALT() and DURATIONS() >>
S [1368] assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off
Q [1369] << HALT() and DURATIONS() and MODE_OUT() >>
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
P [1369] << HALT() and DURATIONS() and MODE_OUT() >>
S [1370] send Pumping_Mode.itm via Pumping_Mode
Q [475] << HALT() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::stop_PumpNetworkKVORate.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end PCA_1.Rate_Controller.i
