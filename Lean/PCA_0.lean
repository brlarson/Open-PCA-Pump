import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# PCA_0:  verification conditions of ../iPCA_Operation_Threads.sysml, ../BLESS_Types.sysml, ../Physical_Types.sysml, ../Platform/Abstract_Devices.sysml, ../Platform/Buses.sysml, ../Platform/CPAL.sysml, ../Platform/Communications.sysml, ../Platform/Device_Drivers.sysml, ../Platform/Feature_Groups.sysml, ../Platform/Functional.sysml, ../Platform/Hardware.sysml, ../Platform/Human_Machine_Interface.sysml, ../Platform/Logging.sysml, ../Platform/Operation.sysml, ../Platform/Peripherals.sysml, ../Platform/Platform.sysml, ../Platform/Platform_Properties.sysml, ../Platform/Safety.sysml, ../Platform/Security.sysml, ../Platform/Separation.sysml, ../Platform/Services.sysml, ../Platform/Storage_Services.sysml, ../iPCA_Assertions.sysml, ../iPCA_Boss.sysml, ../iPCA_Buses.sysml, ../iPCA_Communication.sysml, ../iPCA_Context.sysml, ../iPCA_Control_Panel.sysml, ../iPCA_Drug_Library.sysml, ../iPCA_Feature_Groups.sysml, ../iPCA_HMI.sysml, ../iPCA_Hardware.sysml, ../iPCA_Hazard_Sets.sysml, ../iPCA_Medical_Device.sysml, ../iPCA_Operation.sysml, ../iPCA_Peripherals.sysml, ../iPCA_Power.sysml, ../iPCA_Properties.sysml, ../iPCA_Safety.sysml, ../iPCA_Security.sysml, ../iPCA_Services.sysml, ../iPCA_Types.sysml

Generated from `PCA_0.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace PCA_0.Rate_Controller.i

/-- Rate_Controller.i: Serban's Theorem:  disjunction of execute conditions leaving state CheckPBR, <<M(CheckPBR)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [534] << HALT() and RxOKAY() >>
S [533] ->
Q [594] << ((realOf(I[[patient_bolus_rate::itm::value,now]]) <= 0)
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
    (((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming
      or I[[Rate_Controller::la,now]] = LastAction::PowerOn) and (I[[iPCA_Assertions::RxOKAY,now]] = true))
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
P [546] << BASAL_RATE_A() and PB_DURATION_A() >>
S [545] ->
Q [787] << (((realOf(I[[Rate_Controller::square_duration,now]]) <= 0.0)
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

/-! ### Rate_Controller.i::go

Rate_Controller.i: <<M(powerOn) and x>> A <<M(WaitForRx)>> for go: powerOn-[x]->WaitForRx{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [530] << I[[Rate_Controller::la,now]] = LastAction::PowerOn >>
S [570] // so that what reads the rate and mode has them before priming (2027-01-02)
                first start;
                then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
                  @Assert{k=AssertKind::post; f="<< HALT() and RATE_OUT() >>";} }
                then send infusion_flow_rate.itm via infusion_flow_rate {
                  @Assert{k=AssertKind::post; f="<< HALT() >>";} }
                then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
                  @Assert{k=AssertKind::post; f="<< HALT() and MODE_OUT() >>";} }
                then send Pumping_Mode.itm via Pumping_Mode;
                then done;
Q [532] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::go`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::rxo

Rate_Controller.i: <<M(WaitForRx) and x>> A <<M(CheckPBR)>> for rxo: WaitForRx-[x]->CheckPBR{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [532] << HALT()
           and (begin_infusion@now and (exists v~Item that
                                          v in I[[begin_infusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(WaitForRx) ., now are
                  not (begin_infusion@u and (exists v~Item that
                                               v in
                                                  I[[begin_infusion::incomingBuffer::elements,u]])))
                                                   >>
S [587] first start;
        then accept AadlEvent via begin_infusion {
          @Assert{k=AssertKind::post; f="<< HALT() and begin_infusion@now >>";} }
        then done;
Q [534] << HALT() and RxOKAY() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::rxo`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Rate_Controller.i: <<M(CheckPBR) and x>> -> <<M(Crash)>> for pbr0: CheckPBR-[x]->Crash{}

`P implies Q` at every instant `now`.

```
P [534] << (HALT() and RxOKAY())
           and ((realOf(I[[patient_bolus_rate::itm::value,now]]) <= 0)
               or (realOf(I[[square_bolus_rate::itm::value,now]]) <= 0)) >>
S [594] ->
Q [562] << HALT() >>
``` -/
theorem pbr0 (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << pbr0 : begin_infusion,patient_request_not_too_soon,at_max_drug_per_hour~Occurrence :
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
    ((((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump
      or I[[Rate_Controller::la,now]] = LastAction::StopButton or I[[Rate_Controller::la,now]] = LastAction::EndPriming
      or I[[Rate_Controller::la,now]] = LastAction::PowerOn) and (I[[iPCA_Assertions::RxOKAY,now]] = true))
      and ((realOf(I[[patient_bolus_rate::itm::value,now]]) <= 0)
      or (realOf(I[[square_bolus_rate::itm::value,now]]) <= 0)))
    implies
    ((I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump or I[[Rate_Controller::la,now]] = LastAction::StopButton
      or I[[Rate_Controller::la,now]] = LastAction::EndPriming or I[[Rate_Controller::la,now]] = LastAction::PowerOn))) >>) := by
  po_tauto

/-! ### Rate_Controller.i::pbrok

Rate_Controller.i: <<M(CheckPBR) and x>> A <<M(RxApproved)>> for pbrok: CheckPBR-[x]->RxApproved{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [534] << (HALT() and RxOKAY())
           and ((realOf(I[[patient_bolus_rate::itm::value,now]]) > 0)
               and (realOf(I[[square_bolus_rate::itm::value,now]]) > 0)) >>
S [605] first start;
        then assign pb_duration := vtbi.itm.value / patient_bolus_rate.itm.value {
          @Assert{k=AssertKind::post; f="<< HALT() and RxOKAY() and PB_DURATION_A() >>";} }
        then assign square_duration := vtbi.itm.value / square_bolus_rate.itm.value {
          @Assert{k=AssertKind::post; f="<< HALT() and RxOKAY() and PB_DURATION_A() >>";} }
        then done;
Q [536] << HALT() and RxOKAY() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::pbrok`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::rxpri

Rate_Controller.i: <<M(RxApproved) and x>> A <<M(Priming)>> for rxpri: RxApproved-[x]->Priming{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [536] << (HALT() and RxOKAY() and PB_DURATION_A())
           and (begin_priming@now and (exists v~Item that
                                         v in I[[begin_priming::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(RxApproved) ., now are
                  not (begin_priming@u and (exists v~Item that
                                              v in I[[begin_priming::incomingBuffer::elements,u]])))
                                                  >>
S [618] first start;
        then accept AadlEvent via begin_priming {
          @Assert{k=AssertKind::post; f="<< RxOKAY() and PB_DURATION_A() and begin_priming@now >>";} }
        then assign la := iPCA_Types::LastAction::StartPriming {
          @Assert{k=AssertKind::post; f="<< begin_priming@now and RxOKAY() and "+
            "I[[Rate_Controller::la,now]] = LastAction::StartPriming and PB_DURATION_A() >>";} }
        then assign infusion_flow_rate.itm.value := props.Prime_Rate {
          @Assert{k=AssertKind::post; f="<< RxOKAY() and PB_DURATION_A() and PRIME_RATE() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< RxOKAY() and PB_DURATION_A() and PRIME_RATE() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming {
          @Assert{k=AssertKind::post; f="<< RxOKAY() and PB_DURATION_A() and PRIME_RATE() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [538] << PRIME_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::rxpri`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_end_priming

Rate_Controller.i: <<M(Priming) and x>> A <<M(WaitForStart)>> for prd_end_priming: Priming-[x]->WaitForStart{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [538] << (PRIME_RATE() and PB_DURATION_A())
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
S [639] first start;
        then accept AadlEvent via end_priming {
          @Assert{k=AssertKind::post; f="<< PRIME_RATE() and PB_DURATION_A() and end_priming@now "+
            ">>";} }
        then assign la := iPCA_Types::LastAction::EndPriming {
          @Assert{k=AssertKind::post; f="<< PB_DURATION_A() and I[[Rate_Controller::la,now]] = "+
            "LastAction::EndPriming >>";} }
        then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [540] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::prd_end_priming`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_timeout

Rate_Controller.i: <<M(Priming) and x>> A <<M(WaitForStart)>> for prd_timeout: Priming-[x]->WaitForStart{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [538] << (PRIME_RATE() and PB_DURATION_A())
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
S [661] first start;
        then assign la := iPCA_Types::LastAction::EndPriming {
          @Assert{k=AssertKind::post; f="<< PB_DURATION_A() and I[[Rate_Controller::la,now]] = "+
            "LastAction::EndPriming >>";} }
        then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [540] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::prd_timeout`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pri

Rate_Controller.i: <<M(WaitForStart) and x>> A <<M(Priming)>> for pri: WaitForStart-[x]->Priming{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [540] << (HALT() and PB_DURATION_A())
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
S [680] first start;
        then accept AadlEvent via begin_priming {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and begin_priming@now >>";} }
        then assign la := iPCA_Types::LastAction::StartPriming {
          @Assert{k=AssertKind::post; f="<< begin_priming@now and PB_DURATION_A() and "+
            "I[[Rate_Controller::la,now]] = LastAction::StartPriming >>";} }
        then assign infusion_flow_rate.itm.value := props.Prime_Rate {
          @Assert{k=AssertKind::post; f="<< PRIME_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< PRIME_RATE() and PB_DURATION_A() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming {
          @Assert{k=AssertKind::post; f="<< PRIME_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [538] << PRIME_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::pri`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::sap

Rate_Controller.i: <<M(WaitForStart) and x>> A <<M(PumpBasalRate)>> for sap: WaitForStart-[x]->PumpBasalRate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [540] << (HALT() and PB_DURATION_A())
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
S [701] first start;
        then accept AadlEvent via begin_infusion {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and begin_infusion@now >>";} }
        then assign la := iPCA_Types::LastAction::StartButton {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::StartButton and RxOKAY() and PB_DURATION_A() >>";} }
        then assign infusion_flow_rate.itm.value := basal_rate.itm.value {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [542] << BASAL_RATE_A() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::sap`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::patient_button

Rate_Controller.i: <<M(PumpBasalRate) and x>> A <<M(PumpPatientButtonVTBI)>> for patient_button: PumpBasalRate-[x]->PumpPatientButtonVTBI{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [542] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [722] first start;
        then accept AadlEvent via patient_request_not_too_soon {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and "+
            "patient_request_not_too_soon@now >>";} }
        then assign la := iPCA_Types::LastAction::PatientButton {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::PatientButton and PB_DURATION_A() >>";} }
        then assign infusion_flow_rate.itm.value :=
            if patient_bolus_rate.itm.value + basal_rate.itm.value - props.Max_Rate <= 0.0 [SI::mL/SI::h]
            ? patient_bolus_rate.itm.value + basal_rate.itm.value else props.Max_Rate {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Patient_Bolus {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [544] << PB_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::patient_button`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::vtbi_delivered

Rate_Controller.i: <<M(PumpPatientButtonVTBI) and x>> A <<M(PumpBasalRate)>> for vtbi_delivered: PumpPatientButtonVTBI-[x]->PumpBasalRate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [544] << (PB_RATE() and PB_DURATION_A())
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
S [746] first start;
        then assign la := iPCA_Types::LastAction::ResumeBasal {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::ResumeBasal and PB_DURATION_A() >>";} }
        then assign infusion_flow_rate.itm.value := basal_rate.itm.value {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [542] << BASAL_RATE_A() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::vtbi_delivered`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::choose_duration

Rate_Controller.i: <<M(PumpBasalRate) and x>> A <<M(PumpBasalRate)>> for choose_duration: PumpBasalRate-[x]->PumpBasalRate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [542] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [765] first start;
        then accept AadlEvent via cp_bolus_duration {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and "+
            "cp_bolus_duration@now >>";} }
        then assign square_duration := cp_bolus_duration.itm.value {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() >>";} }
        then done;
Q [542] << BASAL_RATE_A() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::choose_duration`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_request

Rate_Controller.i: <<M(PumpBasalRate) and x>> A <<M(CheckDuration)>> for square_request: PumpBasalRate-[x]->CheckDuration{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [542] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [779] first start;
        then accept AadlEvent via cp_clinician_request_bolus {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and "+
            "cp_clinician_request_bolus@now >>";} }
        then done;
Q [546] << BASAL_RATE_A() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::square_request`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_refused

Rate_Controller.i: <<M(CheckDuration) and x>> A <<M(PumpBasalRate)>> for square_refused: CheckDuration-[x]->PumpBasalRate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [546] << (BASAL_RATE_A() and PB_DURATION_A())
           and (((realOf(I[[Rate_Controller::square_duration,now]]) <= 0.0)
               or (realOf(I[[Rate_Controller::square_duration,now]]) <
               realOf(I[[minimum_time_between_bolus::itm::value,now]])))
               or (realOf(I[[Rate_Controller::square_duration,now]]) > 21600)) >>
S [793] first start;
        then send new AadlEvent() via bolus_refused;
        then done;
Q [542] << BASAL_RATE_A() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::square_refused`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_bolus

Rate_Controller.i: <<M(CheckDuration) and x>> A <<M(PumpCCBRate)>> for square_bolus: CheckDuration-[x]->PumpCCBRate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [546] << (BASAL_RATE_A() and PB_DURATION_A())
           and (((realOf(I[[Rate_Controller::square_duration,now]]) > 0.0)
               and (realOf(I[[Rate_Controller::square_duration,now]]) >=
               realOf(I[[minimum_time_between_bolus::itm::value,now]])))
               and (realOf(I[[Rate_Controller::square_duration,now]]) <= 21600)) >>
S [805] first start;
        then assign square_remaining := square_duration / 1 [SI::s] {
          @Assert{k=AssertKind::post; f="<< PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>";} }
        then assign tla := seconds(localClock.currentTime) {
          @Assert{k=AssertKind::post; f="<< PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>";} }
        then assign la := iPCA_Types::LastAction::StartSquareBolus {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::StartSquareBolus and PB_DURATION_A() and "+
            "BOLUS_DURATION_IN_LIMITS() >>";} }
        then assign infusion_flow_rate.itm.value :=
            if vtbi.itm.value / square_duration + basal_rate.itm.value - props.Max_Rate <= 0.0 [SI::mL/SI::h]
            ? vtbi.itm.value / square_duration + basal_rate.itm.value else props.Max_Rate {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
            "BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
            "BOLUS_DURATION_IN_LIMITS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Clinician_Bolus {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
            "BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [548] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::square_bolus`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_delivered

Rate_Controller.i: <<M(PumpCCBRate) and x>> A <<M(PumpBasalRate)>> for square_delivered: PumpCCBRate-[x]->PumpBasalRate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [548] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [834] first start;
        then assign la := iPCA_Types::LastAction::ResumeBasal {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::ResumeBasal and PB_DURATION_A() >>";} }
        then assign infusion_flow_rate.itm.value := basal_rate.itm.value {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [542] << BASAL_RATE_A() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::square_delivered`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square

Rate_Controller.i: <<M(PumpCCBRate) and x>> A <<M(ButtonDuringSquare)>> for pb_square: PumpCCBRate-[x]->ButtonDuringSquare{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [548] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [853] first start;
        then accept AadlEvent via patient_request_not_too_soon {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
            "BOLUS_DURATION_IN_LIMITS() and "+
            "patient_request_not_too_soon@now >>";} }
        then assign square_remaining :=
            (square_remaining - (seconds(localClock.currentTime) - tla)) as Domain::DurationInSeconds {
          @Assert{k=AssertKind::post; f="<< PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>";} }
        then assign la := iPCA_Types::LastAction::PatientButton {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::PatientButton and PB_DURATION_A() and "+
            "BOLUS_DURATION_IN_LIMITS() >>";} }
        then assign infusion_flow_rate.itm.value :=
            if patient_bolus_rate.itm.value + basal_rate.itm.value - props.Max_Rate <= 0.0 [SI::mL/SI::h]
            ? patient_bolus_rate.itm.value + basal_rate.itm.value else props.Max_Rate {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
            "BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
            "BOLUS_DURATION_IN_LIMITS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Patient_Bolus {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
            "BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [551] << PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::pb_square`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square_delivered

Rate_Controller.i: <<M(ButtonDuringSquare) and x>> A <<M(PumpCCBRate)>> for pb_square_delivered: ButtonDuringSquare-[x]->PumpCCBRate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [551] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [885] first start;
        then assign tla := seconds(localClock.currentTime) {
          @Assert{k=AssertKind::post; f="<< PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>";} }
        then assign la := iPCA_Types::LastAction::ResumeSquareBolus {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::ResumeSquareBolus and PB_DURATION_A() and "+
            "BOLUS_DURATION_IN_LIMITS() >>";} }
        then assign infusion_flow_rate.itm.value :=
            if vtbi.itm.value / square_duration + basal_rate.itm.value - props.Max_Rate <= 0.0 [SI::mL/SI::h]
            ? vtbi.itm.value / square_duration + basal_rate.itm.value else props.Max_Rate {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
            "BOLUS_DURATION_IN_LIMITS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
            "BOLUS_DURATION_IN_LIMITS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Clinician_Bolus {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
            "BOLUS_DURATION_IN_LIMITS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [548] << CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::pb_square_delivered`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure

Rate_Controller.i: <<M(ButtonDuringSquare) and x>> A <<M(PumpingSuspended)>> for alarm_halt_ButtonDuringSquare_hw_detected_failure: ButtonDuringSquare-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [551] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [912] first start;
        then accept AadlEvent via hw_detected_failure {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
            "hw_detected_failure@now >>";} }
        then assign la := iPCA_Types::LastAction::SafetyStopPump {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
        then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely

Rate_Controller.i: <<M(ButtonDuringSquare) and x>> A <<M(PumpingSuspended)>> for alarm_halt_ButtonDuringSquare_stop_pumping_completely: ButtonDuringSquare-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [551] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [934] first start;
        then accept AadlEvent via stop_pumping_completely {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
            "stop_pumping_completely@now >>";} }
        then assign la := iPCA_Types::LastAction::SafetyStopPump {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
        then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure

Rate_Controller.i: <<M(PumpCCBRate) and x>> A <<M(PumpingSuspended)>> for alarm_halt_PumpCCBRate_hw_detected_failure: PumpCCBRate-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [548] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [956] first start;
        then accept AadlEvent via hw_detected_failure {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
            "hw_detected_failure@now >>";} }
        then assign la := iPCA_Types::LastAction::SafetyStopPump {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
        then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely

Rate_Controller.i: <<M(PumpCCBRate) and x>> A <<M(PumpingSuspended)>> for alarm_halt_PumpCCBRate_stop_pumping_completely: PumpCCBRate-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [548] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [978] first start;
        then accept AadlEvent via stop_pumping_completely {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
            "stop_pumping_completely@now >>";} }
        then assign la := iPCA_Types::LastAction::SafetyStopPump {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
        then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
          @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure

Rate_Controller.i: <<M(PumpBasalRate) and x>> A <<M(PumpingSuspended)>> for alarm_halt_PumpBasalRate_hw_detected_failure: PumpBasalRate-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [542] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [1000] first start;
         then accept AadlEvent via hw_detected_failure {
           @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and "+
             "hw_detected_failure@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely

Rate_Controller.i: <<M(PumpBasalRate) and x>> A <<M(PumpingSuspended)>> for alarm_halt_PumpBasalRate_stop_pumping_completely: PumpBasalRate-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [542] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [1022] first start;
         then accept AadlEvent via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and "+
             "stop_pumping_completely@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure

Rate_Controller.i: <<M(PumpPatientButtonVTBI) and x>> A <<M(PumpingSuspended)>> for alarm_halt_PumpPatientButtonVTBI_hw_detected_failure: PumpPatientButtonVTBI-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [544] << (PB_RATE() and PB_DURATION_A())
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
S [1044] first start;
         then accept AadlEvent via hw_detected_failure {
           @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
             "hw_detected_failure@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely

Rate_Controller.i: <<M(PumpPatientButtonVTBI) and x>> A <<M(PumpingSuspended)>> for alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely: PumpPatientButtonVTBI-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [544] << (PB_RATE() and PB_DURATION_A())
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
S [1066] first start;
         then accept AadlEvent via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
             "stop_pumping_completely@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_ButtonDuringSquare

Rate_Controller.i: <<M(ButtonDuringSquare) and x>> A <<M(PumpKVORate)>> for alarm_kvo_ButtonDuringSquare: ButtonDuringSquare-[x]->PumpKVORate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [551] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [1088] first start;
         then accept AadlEvent via pump_at_KVO_rate {
           @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
             "pump_at_KVO_rate@now >>";} }
         then assign la := iPCA_Types::LastAction::KVOalarm {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOalarm "+
             "and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := props.KVO_Rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [554] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_kvo_ButtonDuringSquare`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpCCBRate

Rate_Controller.i: <<M(PumpCCBRate) and x>> A <<M(PumpKVORate)>> for alarm_kvo_PumpCCBRate: PumpCCBRate-[x]->PumpKVORate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [548] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [1110] first start;
         then accept AadlEvent via pump_at_KVO_rate {
           @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
             "pump_at_KVO_rate@now >>";} }
         then assign la := iPCA_Types::LastAction::KVOalarm {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOalarm "+
             "and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := props.KVO_Rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [554] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpCCBRate`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpBasalRate

Rate_Controller.i: <<M(PumpBasalRate) and x>> A <<M(PumpKVORate)>> for alarm_kvo_PumpBasalRate: PumpBasalRate-[x]->PumpKVORate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [542] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [1132] first start;
         then accept AadlEvent via pump_at_KVO_rate {
           @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and "+
             "pump_at_KVO_rate@now >>";} }
         then assign la := iPCA_Types::LastAction::KVOalarm {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOalarm "+
             "and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := props.KVO_Rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [554] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpBasalRate`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI

Rate_Controller.i: <<M(PumpPatientButtonVTBI) and x>> A <<M(PumpKVORate)>> for alarm_kvo_PumpPatientButtonVTBI: PumpPatientButtonVTBI-[x]->PumpKVORate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [544] << (PB_RATE() and PB_DURATION_A())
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
S [1154] first start;
         then accept AadlEvent via pump_at_KVO_rate {
           @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
             "pump_at_KVO_rate@now >>";} }
         then assign la := iPCA_Types::LastAction::KVOalarm {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOalarm "+
             "and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := props.KVO_Rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [554] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpBasalRate

Rate_Controller.i: <<M(PumpBasalRate) and x>> A <<M(WaitForStart)>> for stop_PumpBasalRate: PumpBasalRate-[x]->WaitForStart{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [542] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [1176] first start;
         then accept AadlEvent via halt_infusion {
           @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and "+
             "halt_infusion@now >>";} }
         then assign la := iPCA_Types::LastAction::StopButton {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::StopButton and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [540] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::stop_PumpBasalRate`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpPatientButtonVTBI

Rate_Controller.i: <<M(PumpPatientButtonVTBI) and x>> A <<M(WaitForStart)>> for stop_PumpPatientButtonVTBI: PumpPatientButtonVTBI-[x]->WaitForStart{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [544] << (PB_RATE() and PB_DURATION_A())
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
S [1198] first start;
         then accept AadlEvent via halt_infusion {
           @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
             "halt_infusion@now >>";} }
         then assign la := iPCA_Types::LastAction::StopButton {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::StopButton and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [540] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::stop_PumpPatientButtonVTBI`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpCCBRate

Rate_Controller.i: <<M(PumpCCBRate) and x>> A <<M(WaitForStart)>> for stop_PumpCCBRate: PumpCCBRate-[x]->WaitForStart{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [548] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [1220] first start;
         then accept AadlEvent via halt_infusion {
           @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
             "halt_infusion@now >>";} }
         then assign la := iPCA_Types::LastAction::StopButton {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::StopButton and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [540] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::stop_PumpCCBRate`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_ButtonDuringSquare

Rate_Controller.i: <<M(ButtonDuringSquare) and x>> A <<M(WaitForStart)>> for stop_ButtonDuringSquare: ButtonDuringSquare-[x]->WaitForStart{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [551] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [1242] first start;
         then accept AadlEvent via halt_infusion {
           @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
             "halt_infusion@now >>";} }
         then assign la := iPCA_Types::LastAction::StopButton {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::StopButton and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [540] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::stop_ButtonDuringSquare`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpKVORate

Rate_Controller.i: <<M(PumpKVORate) and x>> A <<M(PumpingSuspended)>> for stop_PumpKVORate: PumpKVORate-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [554] << (KVO_RATE() and PB_DURATION_A())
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
S [1264] first start;
         then accept AadlEvent via halt_infusion {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and "+
             "halt_infusion@now >>";} }
         then assign la := iPCA_Types::LastAction::StopButton {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::StopButton and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::stop_PumpKVORate`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure

Rate_Controller.i: <<M(WaitForStart) and x>> A <<M(PumpingSuspended)>> for alarm_halt_WaitForStart_hw_detected_failure: WaitForStart-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [540] << (HALT() and PB_DURATION_A())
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
S [1286] first start;
         then accept AadlEvent via hw_detected_failure {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and "+
             "hw_detected_failure@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely

Rate_Controller.i: <<M(WaitForStart) and x>> A <<M(PumpingSuspended)>> for alarm_halt_WaitForStart_stop_pumping_completely: WaitForStart-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [540] << (HALT() and PB_DURATION_A())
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
S [1308] first start;
         then accept AadlEvent via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and "+
             "stop_pumping_completely@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Priming_hw_detected_failure

Rate_Controller.i: <<M(Priming) and x>> A <<M(PumpingSuspended)>> for alarm_halt_Priming_hw_detected_failure: Priming-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [538] << (PRIME_RATE() and PB_DURATION_A())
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
S [1330] first start;
         then accept AadlEvent via hw_detected_failure {
           @Assert{k=AssertKind::post; f="<< PRIME_RATE() and PB_DURATION_A() and "+
             "hw_detected_failure@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_Priming_hw_detected_failure`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely

Rate_Controller.i: <<M(Priming) and x>> A <<M(PumpingSuspended)>> for alarm_halt_Priming_stop_pumping_completely: Priming-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [538] << (PRIME_RATE() and PB_DURATION_A())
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
S [1352] first start;
         then accept AadlEvent via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< PRIME_RATE() and PB_DURATION_A() and "+
             "stop_pumping_completely@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_Priming_stop_pumping_completely`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure

Rate_Controller.i: <<M(PumpKVORate) and x>> A <<M(PumpingSuspended)>> for alarm_halt_PumpKVORate_hw_detected_failure: PumpKVORate-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [554] << (KVO_RATE() and PB_DURATION_A())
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
S [1374] first start;
         then accept AadlEvent via hw_detected_failure {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and "+
             "hw_detected_failure@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpKVORate_hw_detected_failure`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely

Rate_Controller.i: <<M(PumpKVORate) and x>> A <<M(PumpingSuspended)>> for alarm_halt_PumpKVORate_stop_pumping_completely: PumpKVORate-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [554] << (KVO_RATE() and PB_DURATION_A())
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
S [1396] first start;
         then accept AadlEvent via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and "+
             "stop_pumping_completely@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpKVORate_stop_pumping_completely`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_WaitForStart

Rate_Controller.i: <<M(WaitForStart) and x>> A <<M(PumpingSuspended)>> for alarm_kvo_WaitForStart: WaitForStart-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [540] << (HALT() and PB_DURATION_A())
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
S [1418] first start;
         then accept AadlEvent via pump_at_KVO_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and "+
             "pump_at_KVO_rate@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_kvo_WaitForStart`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_Priming

Rate_Controller.i: <<M(Priming) and x>> A <<M(PumpingSuspended)>> for alarm_kvo_Priming: Priming-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [538] << (PRIME_RATE() and PB_DURATION_A())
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
S [1440] first start;
         then accept AadlEvent via pump_at_KVO_rate {
           @Assert{k=AssertKind::post; f="<< PRIME_RATE() and PB_DURATION_A() and "+
             "pump_at_KVO_rate@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_kvo_Priming`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpBasalRate

Rate_Controller.i: <<M(PumpBasalRate) and x>> A <<M(PumpNetworkKVORate)>> for network_kvo_PumpBasalRate: PumpBasalRate-[x]->PumpNetworkKVORate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [542] << (BASAL_RATE_A() and PB_DURATION_A())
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
S [1462] first start;
         then accept AadlEvent via network_KVO_rate {
           @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and "+
             "network_KVO_rate@now >>";} }
         then assign la := iPCA_Types::LastAction::KVOcommand {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOcommand "+
             "and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := props.KVO_Rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [556] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::network_kvo_PumpBasalRate`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpPatientButtonVTBI

Rate_Controller.i: <<M(PumpPatientButtonVTBI) and x>> A <<M(PumpNetworkKVORate)>> for network_kvo_PumpPatientButtonVTBI: PumpPatientButtonVTBI-[x]->PumpNetworkKVORate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [544] << (PB_RATE() and PB_DURATION_A())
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
S [1484] first start;
         then accept AadlEvent via network_KVO_rate {
           @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
             "network_KVO_rate@now >>";} }
         then assign la := iPCA_Types::LastAction::KVOcommand {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOcommand "+
             "and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := props.KVO_Rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [556] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::network_kvo_PumpPatientButtonVTBI`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpCCBRate

Rate_Controller.i: <<M(PumpCCBRate) and x>> A <<M(PumpNetworkKVORate)>> for network_kvo_PumpCCBRate: PumpCCBRate-[x]->PumpNetworkKVORate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [548] << (CCB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [1506] first start;
         then accept AadlEvent via network_KVO_rate {
           @Assert{k=AssertKind::post; f="<< CCB_RATE() and PB_DURATION_A() and "+
             "network_KVO_rate@now >>";} }
         then assign la := iPCA_Types::LastAction::KVOcommand {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOcommand "+
             "and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := props.KVO_Rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [556] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::network_kvo_PumpCCBRate`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_ButtonDuringSquare

Rate_Controller.i: <<M(ButtonDuringSquare) and x>> A <<M(PumpNetworkKVORate)>> for network_kvo_ButtonDuringSquare: ButtonDuringSquare-[x]->PumpNetworkKVORate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [551] << (PB_RATE() and PB_DURATION_A() and BOLUS_DURATION_IN_LIMITS())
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
S [1528] first start;
         then accept AadlEvent via network_KVO_rate {
           @Assert{k=AssertKind::post; f="<< PB_RATE() and PB_DURATION_A() and "+
             "network_KVO_rate@now >>";} }
         then assign la := iPCA_Types::LastAction::KVOcommand {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOcommand "+
             "and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := props.KVO_Rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [556] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::network_kvo_ButtonDuringSquare`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::resume_network_kvo

Rate_Controller.i: <<M(PumpNetworkKVORate) and x>> A <<M(PumpBasalRate)>> for resume_network_kvo: PumpNetworkKVORate-[x]->PumpBasalRate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [556] << (KVO_RATE() and PB_DURATION_A())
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
S [1550] first start;
         then accept AadlEvent via begin_infusion {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and begin_infusion@now >>";} }
         then assign la := iPCA_Types::LastAction::StartButton {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::StartButton and RxOKAY() and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := basal_rate.itm.value {
           @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal {
           @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [542] << BASAL_RATE_A() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::resume_network_kvo`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpNetworkKVORate

Rate_Controller.i: <<M(PumpNetworkKVORate) and x>> A <<M(PumpKVORate)>> for alarm_kvo_PumpNetworkKVORate: PumpNetworkKVORate-[x]->PumpKVORate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [556] << (KVO_RATE() and PB_DURATION_A())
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
S [1571] first start;
         then accept AadlEvent via pump_at_KVO_rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and "+
             "pump_at_KVO_rate@now >>";} }
         then assign la := iPCA_Types::LastAction::KVOalarm {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOalarm "+
             "and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := props.KVO_Rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [554] << KVO_RATE() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpNetworkKVORate`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure

Rate_Controller.i: <<M(PumpNetworkKVORate) and x>> A <<M(PumpingSuspended)>> for alarm_halt_PumpNetworkKVORate_hw_detected_failure: PumpNetworkKVORate-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [556] << (KVO_RATE() and PB_DURATION_A())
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
S [1593] first start;
         then accept AadlEvent via hw_detected_failure {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and "+
             "hw_detected_failure@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely

Rate_Controller.i: <<M(PumpNetworkKVORate) and x>> A <<M(PumpingSuspended)>> for alarm_halt_PumpNetworkKVORate_stop_pumping_completely: PumpNetworkKVORate-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [556] << (KVO_RATE() and PB_DURATION_A())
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
S [1615] first start;
         then accept AadlEvent via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and "+
             "stop_pumping_completely@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::SafetyStopPump and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpNetworkKVORate

Rate_Controller.i: <<M(PumpNetworkKVORate) and x>> A <<M(WaitForStart)>> for stop_PumpNetworkKVORate: PumpNetworkKVORate-[x]->WaitForStart{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [556] << (KVO_RATE() and PB_DURATION_A())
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
S [1637] first start;
         then accept AadlEvent via halt_infusion {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and PB_DURATION_A() and "+
             "halt_infusion@now >>";} }
         then assign la := iPCA_Types::LastAction::StopButton {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::StopButton and PB_DURATION_A() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and PB_DURATION_A() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [540] << HALT() and PB_DURATION_A() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::stop_PumpNetworkKVORate`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::flush_WaitForStart

Rate_Controller.i: <<M(WaitForStart) and x>> A <<M(Flushing)>> for flush_WaitForStart: WaitForStart-[x]->Flushing{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [540] << (HALT() and PB_DURATION_A())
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
S [1659] first start;
         then accept AadlEvent via begin_flushing {
           @Assert{k=AssertKind::post; f="<< HALT() and begin_flushing@now >>";} }
         then assign la := iPCA_Types::LastAction::StartPriming {
           @Assert{k=AssertKind::post; f="<< begin_flushing@now and "+
             "I[[Rate_Controller::la,now]] = LastAction::StartPriming >>";} }
         then assign infusion_flow_rate.itm.value := props.Prime_Rate {
           @Assert{k=AssertKind::post; f="<< PRIME_RATE() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< PRIME_RATE() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming {
           @Assert{k=AssertKind::post; f="<< PRIME_RATE() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [560] << PRIME_RATE() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::flush_WaitForStart`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::flush_PumpingSuspended

Rate_Controller.i: <<M(PumpingSuspended) and x>> A <<M(Flushing)>> for flush_PumpingSuspended: PumpingSuspended-[x]->Flushing{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [558] << HALT()
           and (begin_flushing@now and (exists v~Item that
                                          v in I[[begin_flushing::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpingSuspended) ., now are
                  not (begin_flushing@u and (exists v~Item that
                                               v in
                                                  I[[begin_flushing::incomingBuffer::elements,u]])))
                                                   >>
S [1680] first start;
         then accept AadlEvent via begin_flushing {
           @Assert{k=AssertKind::post; f="<< HALT() and begin_flushing@now >>";} }
         then assign la := iPCA_Types::LastAction::StartPriming {
           @Assert{k=AssertKind::post; f="<< begin_flushing@now and "+
             "I[[Rate_Controller::la,now]] = LastAction::StartPriming >>";} }
         then assign infusion_flow_rate.itm.value := props.Prime_Rate {
           @Assert{k=AssertKind::post; f="<< PRIME_RATE() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< PRIME_RATE() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming {
           @Assert{k=AssertKind::post; f="<< PRIME_RATE() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [560] << PRIME_RATE() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::flush_PumpingSuspended`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::end_flush

Rate_Controller.i: <<M(Flushing) and x>> A <<M(PumpingSuspended)>> for end_flush: Flushing-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [560] << PRIME_RATE()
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
S [1701] first start;
         then accept AadlEvent via end_flushing {
           @Assert{k=AssertKind::post; f="<< PRIME_RATE() and end_flushing@now >>";} }
         then assign la := iPCA_Types::LastAction::EndPriming {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::EndPriming >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::end_flush`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure

Rate_Controller.i: <<M(Flushing) and x>> A <<M(PumpingSuspended)>> for alarm_halt_Flushing_hw_detected_failure: Flushing-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [560] << PRIME_RATE()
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
S [1721] first start;
         then accept AadlEvent via hw_detected_failure {
           @Assert{k=AssertKind::post; f="<< PRIME_RATE() and hw_detected_failure@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_Flushing_hw_detected_failure`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely

Rate_Controller.i: <<M(Flushing) and x>> A <<M(PumpingSuspended)>> for alarm_halt_Flushing_stop_pumping_completely: Flushing-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [560] << PRIME_RATE()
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
S [1741] first start;
         then accept AadlEvent via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< PRIME_RATE() and stop_pumping_completely@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::SafetyStopPump >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [558] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_Flushing_stop_pumping_completely`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end PCA_0.Rate_Controller.i
