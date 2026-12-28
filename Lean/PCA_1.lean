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
P [394] << RxOKAY() >>
S [393] ->
Q [434] << ((realOf(I[[patient_bolus_rate::itm::value,now]]) <= 0.0)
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

/-! ### Rate_Controller.i::rxo.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for rxo

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::rxo
By: reduce succession
P [423] << (begin_infusion@now and (exists v~Item that
                                      v in I[[begin_infusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(WaitForRx) ., now are
                  not (begin_infusion@u and (exists v~Item that
                                               v in
                                                  I[[begin_infusion::incomingBuffer::elements,u]])))
                                                   >>
S [428] accept AadlEvent via begin_infusion
Q [429] << begin_infusion@now >>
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
P [429] << begin_infusion@now >>
S [430] ->
Q [394] << RxOKAY() >>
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

/-! ### Rate_Controller.i::pbrok.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for pbrok

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pbrok
By: reduce succession
P [394] << RxOKAY()
           and ((realOf(I[[patient_bolus_rate::itm::value,now]]) > 0.0)
               and (realOf(I[[square_bolus_rate::itm::value,now]]) > 0.0)) >>
S [444] assign pb_duration := 3600.0 * vtbi.itm.value / patient_bolus_rate.itm.value
Q [445] << RxOKAY() and PB_DURATION_A() and realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) > 0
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
P [445] << RxOKAY() and PB_DURATION_A() and realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) > 0
               >>
S [447] assign square_duration := 3600.0 * vtbi.itm.value / square_bolus_rate.itm.value
Q [448] << RxOKAY() and PB_DURATION_A() and SQUARE_DURATION_A() >>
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
P [448] << RxOKAY() and PB_DURATION_A() and SQUARE_DURATION_A() >>
S [450] ->
Q [396] << RxOKAY() and DURATIONS() >>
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

/-! ### Rate_Controller.i::rxpri.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for rxpri

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::rxpri
By: reduce succession
P [396] << (RxOKAY() and DURATIONS())
           and (begin_priming@now and (exists v~Item that
                                         v in I[[begin_priming::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(RxApproved) ., now are
                  not (begin_priming@u and (exists v~Item that
                                              v in I[[begin_priming::incomingBuffer::elements,u]])))
                                                  >>
S [459] accept AadlEvent via begin_priming
Q [460] << RxOKAY() and DURATIONS() and begin_priming@now >>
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
P [460] << RxOKAY() and DURATIONS() and begin_priming@now >>
S [461] assign la := iPCA_Types::LastAction::StartPriming
Q [462] << begin_priming@now and RxOKAY() and I[[Rate_Controller::la,now]] =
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
P [462] << begin_priming@now and RxOKAY() and I[[Rate_Controller::la,now]] =
               LastAction::StartPriming and DURATIONS() >>
S [464] assign infusion_flow_rate.itm.value := iPCA_Properties::Prime_Rate as iPCA_Types::FlowRate
Q [465] << RxOKAY() and DURATIONS() and PRIME_RATE() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::rxpri.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::rxpri.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for rxpri

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::rxpri
By: reduce succession
P [465] << RxOKAY() and DURATIONS() and PRIME_RATE() and RATE_OUT() >>
S [466] send infusion_flow_rate.itm via infusion_flow_rate
Q [398] << PRIME_RATE() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::rxpri.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_end_priming.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for prd_end_priming

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::prd_end_priming
By: reduce succession
P [398] << (PRIME_RATE() and DURATIONS())
           and (end_priming@now and (exists v~Item that
                                       v in I[[end_priming::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(Priming) ., now are
                  not ((end_priming@u and (exists v~Item that
                                             v in I[[end_priming::incomingBuffer::elements,u]]))
                                                 or TimedOut({begin_priming},6.0,u))) >>
S [476] accept AadlEvent via end_priming
Q [477] << PRIME_RATE() and DURATIONS() and end_priming@now >>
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
P [477] << PRIME_RATE() and DURATIONS() and end_priming@now >>
S [479] assign la := iPCA_Types::LastAction::EndPriming
Q [480] << DURATIONS() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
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
P [480] << DURATIONS() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
S [482] assign infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate
Q [483] << HALT() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::prd_end_priming.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_end_priming.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for prd_end_priming

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::prd_end_priming
By: reduce succession
P [483] << HALT() and DURATIONS() and RATE_OUT() >>
S [484] send infusion_flow_rate.itm via infusion_flow_rate
Q [400] << HALT() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::prd_end_priming.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_timeout.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for prd_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::prd_timeout
By: reduce succession
P [398] << (PRIME_RATE() and DURATIONS())
           and TimedOut({begin_priming},6.0,now)
           and (forall u~Instant in birth(Priming) ., now are
                  not ((end_priming@u and (exists v~Item that
                                             v in I[[end_priming::incomingBuffer::elements,u]]))
                                                 or TimedOut({begin_priming},6.0,u))) >>
S [494] assign la := iPCA_Types::LastAction::EndPriming
Q [495] << DURATIONS() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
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
P [495] << DURATIONS() and I[[Rate_Controller::la,now]] = LastAction::EndPriming >>
S [497] assign infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate
Q [498] << HALT() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::prd_timeout.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_timeout.3

Rate_Controller.i: <<Q2>> S3 <<Q>> in sequential composition for prd_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::prd_timeout
By: reduce succession
P [498] << HALT() and DURATIONS() and RATE_OUT() >>
S [499] send infusion_flow_rate.itm via infusion_flow_rate
Q [400] << HALT() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::prd_timeout.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pri.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for pri

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pri
By: reduce succession
P [400] << (HALT() and DURATIONS())
           and (begin_priming@now and (exists v~Item that
                                         v in I[[begin_priming::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(WaitForStart) ., now are
                  not ((begin_priming@u and (exists v~Item that
                                               v in I[[begin_priming::incomingBuffer::elements,u]]))
                                                   or (begin_infusion@u and (exists v~Item that
                                                         v in
                                                 I[[begin_infusion::incomingBuffer::elements,u]]))))
                                                             >>
S [509] accept AadlEvent via begin_priming
Q [510] << HALT() and DURATIONS() and begin_priming@now >>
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
P [510] << HALT() and DURATIONS() and begin_priming@now >>
S [511] assign la := iPCA_Types::LastAction::StartPriming
Q [512] << begin_priming@now and DURATIONS() and I[[Rate_Controller::la,now]] =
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
P [512] << begin_priming@now and DURATIONS() and I[[Rate_Controller::la,now]] =
               LastAction::StartPriming >>
S [514] assign infusion_flow_rate.itm.value := iPCA_Properties::Prime_Rate as iPCA_Types::FlowRate
Q [515] << PRIME_RATE() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pri.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pri.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for pri

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pri
By: reduce succession
P [515] << PRIME_RATE() and DURATIONS() and RATE_OUT() >>
S [516] send infusion_flow_rate.itm via infusion_flow_rate
Q [398] << PRIME_RATE() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pri.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::sap.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for sap

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::sap
By: reduce succession
P [400] << (HALT() and DURATIONS())
           and (begin_infusion@now and (exists v~Item that
                                          v in I[[begin_infusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(WaitForStart) ., now are
                  not ((begin_priming@u and (exists v~Item that
                                               v in I[[begin_priming::incomingBuffer::elements,u]]))
                                                   or (begin_infusion@u and (exists v~Item that
                                                         v in
                                                 I[[begin_infusion::incomingBuffer::elements,u]]))))
                                                             >>
S [526] accept AadlEvent via begin_infusion
Q [527] << HALT() and DURATIONS() and begin_infusion@now >>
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
P [527] << HALT() and DURATIONS() and begin_infusion@now >>
S [528] assign la := iPCA_Types::LastAction::StartButton
Q [529] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY() and DURATIONS() >>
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
P [529] << I[[Rate_Controller::la,now]] = LastAction::StartButton and RxOKAY() and DURATIONS() >>
S [531] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [532] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::sap.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::sap.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for sap

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::sap
By: reduce succession
P [532] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
S [533] send infusion_flow_rate.itm via infusion_flow_rate
Q [402] << BASAL_RATE_A() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::sap.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::patient_button.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for patient_button

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::patient_button
By: reduce succession
P [402] << (BASAL_RATE_A() and DURATIONS())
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
S [543] accept AadlEvent via patient_request_not_too_soon
Q [544] << BASAL_RATE_A() and DURATIONS() and patient_request_not_too_soon@now >>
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
P [544] << BASAL_RATE_A() and DURATIONS() and patient_request_not_too_soon@now >>
S [546] assign la := iPCA_Types::LastAction::PatientButton
Q [547] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and DURATIONS() >>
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
P [547] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and DURATIONS() >>
S [549] assign infusion_flow_rate.itm.value := patient_bolus_rate.itm.value
Q [550] << PB_RATE() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::patient_button.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::patient_button.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for patient_button

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::patient_button
By: reduce succession
P [550] << PB_RATE() and DURATIONS() and RATE_OUT() >>
S [551] send infusion_flow_rate.itm via infusion_flow_rate
Q [404] << PB_RATE() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::patient_button.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::vtbi_delivered.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for vtbi_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::vtbi_delivered
By: reduce succession
P [404] << (PB_RATE() and DURATIONS())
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
S [561] assign la := iPCA_Types::LastAction::ResumeBasal
Q [562] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and DURATIONS() >>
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
P [562] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and DURATIONS() >>
S [564] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [565] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::vtbi_delivered.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::vtbi_delivered.3

Rate_Controller.i: <<Q2>> S3 <<Q>> in sequential composition for vtbi_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::vtbi_delivered
By: reduce succession
P [565] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
S [566] send infusion_flow_rate.itm via infusion_flow_rate
Q [402] << BASAL_RATE_A() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::vtbi_delivered.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_bolus.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for square_bolus

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_bolus
By: reduce succession
P [402] << (BASAL_RATE_A() and DURATIONS())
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
S [576] accept AadlEvent via cp_clinician_request_bolus
Q [577] << BASAL_RATE_A() and DURATIONS() and cp_clinician_request_bolus@now >>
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
P [577] << BASAL_RATE_A() and DURATIONS() and cp_clinician_request_bolus@now >>
S [579] assign la := iPCA_Types::LastAction::StartSquareBolus
Q [580] << I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus and DURATIONS() >>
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
P [580] << I[[Rate_Controller::la,now]] = LastAction::StartSquareBolus and DURATIONS() >>
S [582] assign infusion_flow_rate.itm.value := square_bolus_rate.itm.value
Q [583] << CCB_RATE() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_bolus.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_bolus.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for square_bolus

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_bolus
By: reduce succession
P [583] << CCB_RATE() and DURATIONS() and RATE_OUT() >>
S [584] send infusion_flow_rate.itm via infusion_flow_rate
Q [406] << CCB_RATE() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_bolus.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_delivered.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for square_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_delivered
By: reduce succession
P [406] << (CCB_RATE() and DURATIONS())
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
S [594] assign la := iPCA_Types::LastAction::ResumeBasal
Q [595] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and DURATIONS() >>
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
P [595] << I[[Rate_Controller::la,now]] = LastAction::ResumeBasal and DURATIONS() >>
S [597] assign infusion_flow_rate.itm.value := basal_rate.itm.value
Q [598] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_delivered.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_delivered.3

Rate_Controller.i: <<Q2>> S3 <<Q>> in sequential composition for square_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::square_delivered
By: reduce succession
P [598] << BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>
S [599] send infusion_flow_rate.itm via infusion_flow_rate
Q [402] << BASAL_RATE_A() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::square_delivered.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for pb_square

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square
By: reduce succession
P [406] << (CCB_RATE() and DURATIONS())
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
S [609] accept AadlEvent via patient_request_not_too_soon
Q [610] << CCB_RATE() and DURATIONS() and patient_request_not_too_soon@now >>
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
P [610] << CCB_RATE() and DURATIONS() and patient_request_not_too_soon@now >>
S [612] assign la := iPCA_Types::LastAction::PatientButton
Q [613] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and DURATIONS() >>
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
P [613] << I[[Rate_Controller::la,now]] = LastAction::PatientButton and DURATIONS() >>
S [615] assign infusion_flow_rate.itm.value := patient_bolus_rate.itm.value
Q [616] << PB_RATE() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for pb_square

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square
By: reduce succession
P [616] << PB_RATE() and DURATIONS() and RATE_OUT() >>
S [617] send infusion_flow_rate.itm via infusion_flow_rate
Q [408] << PB_RATE() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square_delivered.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for pb_square_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square_delivered
By: reduce succession
P [408] << (PB_RATE() and DURATIONS())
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
S [627] assign la := iPCA_Types::LastAction::ResumeSquareBolus
Q [628] << I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus and DURATIONS() >>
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
P [628] << I[[Rate_Controller::la,now]] = LastAction::ResumeSquareBolus and DURATIONS() >>
S [630] assign infusion_flow_rate.itm.value := square_bolus_rate.itm.value
Q [631] << CCB_RATE() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square_delivered.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square_delivered.3

Rate_Controller.i: <<Q2>> S3 <<Q>> in sequential composition for pb_square_delivered

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::pb_square_delivered
By: reduce succession
P [631] << CCB_RATE() and DURATIONS() and RATE_OUT() >>
S [632] send infusion_flow_rate.itm via infusion_flow_rate
Q [406] << CCB_RATE() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::pb_square_delivered.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_ButtonDuringSquare_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure
By: reduce succession
P [408] << (PB_RATE() and DURATIONS())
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
S [642] accept AadlEvent via hw_detected_failure
Q [643] << PB_RATE() and DURATIONS() and hw_detected_failure@now >>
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
P [643] << PB_RATE() and DURATIONS() and hw_detected_failure@now >>
S [645] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [646] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [646] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [648] assign infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate
Q [649] << HALT() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for alarm_halt_ButtonDuringSquare_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure
By: reduce succession
P [649] << HALT() and DURATIONS() and RATE_OUT() >>
S [650] send infusion_flow_rate.itm via infusion_flow_rate
Q [412] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_ButtonDuringSquare_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely
By: reduce succession
P [408] << (PB_RATE() and DURATIONS())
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
S [660] accept AadlEvent via stop_pumping_completely
Q [661] << PB_RATE() and DURATIONS() and stop_pumping_completely@now >>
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
P [661] << PB_RATE() and DURATIONS() and stop_pumping_completely@now >>
S [663] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [664] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [664] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [666] assign infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate
Q [667] << HALT() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for alarm_halt_ButtonDuringSquare_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely
By: reduce succession
P [667] << HALT() and DURATIONS() and RATE_OUT() >>
S [668] send infusion_flow_rate.itm via infusion_flow_rate
Q [412] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_PumpCCBRate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure
By: reduce succession
P [406] << (CCB_RATE() and DURATIONS())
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
S [678] accept AadlEvent via hw_detected_failure
Q [679] << CCB_RATE() and DURATIONS() and hw_detected_failure@now >>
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
P [679] << CCB_RATE() and DURATIONS() and hw_detected_failure@now >>
S [681] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [682] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [682] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [684] assign infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate
Q [685] << HALT() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for alarm_halt_PumpCCBRate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure
By: reduce succession
P [685] << HALT() and DURATIONS() and RATE_OUT() >>
S [686] send infusion_flow_rate.itm via infusion_flow_rate
Q [412] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_PumpCCBRate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely
By: reduce succession
P [406] << (CCB_RATE() and DURATIONS())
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
S [696] accept AadlEvent via stop_pumping_completely
Q [697] << CCB_RATE() and DURATIONS() and stop_pumping_completely@now >>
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
P [697] << CCB_RATE() and DURATIONS() and stop_pumping_completely@now >>
S [699] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [700] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [700] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [702] assign infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate
Q [703] << HALT() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for alarm_halt_PumpCCBRate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely
By: reduce succession
P [703] << HALT() and DURATIONS() and RATE_OUT() >>
S [704] send infusion_flow_rate.itm via infusion_flow_rate
Q [412] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_PumpBasalRate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure
By: reduce succession
P [402] << (BASAL_RATE_A() and DURATIONS())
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
S [714] accept AadlEvent via hw_detected_failure
Q [715] << BASAL_RATE_A() and DURATIONS() and hw_detected_failure@now >>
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
P [715] << BASAL_RATE_A() and DURATIONS() and hw_detected_failure@now >>
S [717] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [718] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [718] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [720] assign infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate
Q [721] << HALT() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for alarm_halt_PumpBasalRate_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure
By: reduce succession
P [721] << HALT() and DURATIONS() and RATE_OUT() >>
S [722] send infusion_flow_rate.itm via infusion_flow_rate
Q [412] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_PumpBasalRate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely
By: reduce succession
P [402] << (BASAL_RATE_A() and DURATIONS())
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
S [732] accept AadlEvent via stop_pumping_completely
Q [733] << BASAL_RATE_A() and DURATIONS() and stop_pumping_completely@now >>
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
P [733] << BASAL_RATE_A() and DURATIONS() and stop_pumping_completely@now >>
S [735] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [736] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [736] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [738] assign infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate
Q [739] << HALT() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for alarm_halt_PumpBasalRate_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely
By: reduce succession
P [739] << HALT() and DURATIONS() and RATE_OUT() >>
S [740] send infusion_flow_rate.itm via infusion_flow_rate
Q [412] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_PumpPatientButtonVTBI_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure
By: reduce succession
P [404] << (PB_RATE() and DURATIONS())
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
S [750] accept AadlEvent via hw_detected_failure
Q [751] << PB_RATE() and DURATIONS() and hw_detected_failure@now >>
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
P [751] << PB_RATE() and DURATIONS() and hw_detected_failure@now >>
S [753] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [754] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [754] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [756] assign infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate
Q [757] << HALT() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for alarm_halt_PumpPatientButtonVTBI_hw_detected_failure

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure
By: reduce succession
P [757] << HALT() and DURATIONS() and RATE_OUT() >>
S [758] send infusion_flow_rate.itm via infusion_flow_rate
Q [412] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely
By: reduce succession
P [404] << (PB_RATE() and DURATIONS())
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
S [768] accept AadlEvent via stop_pumping_completely
Q [769] << PB_RATE() and DURATIONS() and stop_pumping_completely@now >>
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
P [769] << PB_RATE() and DURATIONS() and stop_pumping_completely@now >>
S [771] assign la := iPCA_Types::LastAction::SafetyStopPump
Q [772] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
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
P [772] << I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump and DURATIONS() >>
S [774] assign infusion_flow_rate.itm.value := 0.0 as iPCA_Types::FlowRate
Q [775] << HALT() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely
By: reduce succession
P [775] << HALT() and DURATIONS() and RATE_OUT() >>
S [776] send infusion_flow_rate.itm via infusion_flow_rate
Q [412] << HALT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_ButtonDuringSquare.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_kvo_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_ButtonDuringSquare
By: reduce succession
P [408] << (PB_RATE() and DURATIONS())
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
S [786] accept AadlEvent via pump_at_KVO_rate
Q [787] << PB_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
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
P [787] << PB_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
S [789] assign la := iPCA_Types::LastAction::KVOalarm
Q [790] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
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
P [790] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
S [792] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate as iPCA_Types::FlowRate
Q [793] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_ButtonDuringSquare.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_ButtonDuringSquare.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for alarm_kvo_ButtonDuringSquare

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_ButtonDuringSquare
By: reduce succession
P [793] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [794] send infusion_flow_rate.itm via infusion_flow_rate
Q [410] << KVO_RATE() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_ButtonDuringSquare.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpCCBRate.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_kvo_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpCCBRate
By: reduce succession
P [406] << (CCB_RATE() and DURATIONS())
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
S [804] accept AadlEvent via pump_at_KVO_rate
Q [805] << CCB_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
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
P [805] << CCB_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
S [807] assign la := iPCA_Types::LastAction::KVOalarm
Q [808] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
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
P [808] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
S [810] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate as iPCA_Types::FlowRate
Q [811] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpCCBRate.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpCCBRate.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for alarm_kvo_PumpCCBRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpCCBRate
By: reduce succession
P [811] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [812] send infusion_flow_rate.itm via infusion_flow_rate
Q [410] << KVO_RATE() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpCCBRate.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpBasalRate.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_kvo_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpBasalRate
By: reduce succession
P [402] << (BASAL_RATE_A() and DURATIONS())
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
S [822] accept AadlEvent via pump_at_KVO_rate
Q [823] << BASAL_RATE_A() and DURATIONS() and pump_at_KVO_rate@now >>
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
P [823] << BASAL_RATE_A() and DURATIONS() and pump_at_KVO_rate@now >>
S [825] assign la := iPCA_Types::LastAction::KVOalarm
Q [826] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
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
P [826] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
S [828] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate as iPCA_Types::FlowRate
Q [829] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpBasalRate.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpBasalRate.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for alarm_kvo_PumpBasalRate

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpBasalRate
By: reduce succession
P [829] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [830] send infusion_flow_rate.itm via infusion_flow_rate
Q [410] << KVO_RATE() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpBasalRate.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.1

Rate_Controller.i: <<P>> S1 <<Q1>> in sequential composition for alarm_kvo_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI
By: reduce succession
P [404] << (PB_RATE() and DURATIONS())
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
S [840] accept AadlEvent via pump_at_KVO_rate
Q [841] << PB_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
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
P [841] << PB_RATE() and DURATIONS() and pump_at_KVO_rate@now >>
S [843] assign la := iPCA_Types::LastAction::KVOalarm
Q [844] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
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
P [844] << I[[Rate_Controller::la,now]] = LastAction::KVOalarm and DURATIONS() >>
S [846] assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate as iPCA_Types::FlowRate
Q [847] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.4

Rate_Controller.i: <<Q3>> S4 <<Q>> in sequential composition for alarm_kvo_PumpPatientButtonVTBI

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI
By: reduce succession
P [847] << KVO_RATE() and DURATIONS() and RATE_OUT() >>
S [848] send infusion_flow_rate.itm via infusion_flow_rate
Q [410] << KVO_RATE() and DURATIONS() >>
```

Reduced in `PCA_2` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end PCA_1.Rate_Controller.i
