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

/-! ### Rate_Controller.i::rxo

Rate_Controller.i: <<M(WaitForRx) and x>> A <<M(CheckPBR)>> for rxo: WaitForRx-[x]->CheckPBR{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [500] << (begin_infusion@now and (exists v~Item that
                                      v in I[[begin_infusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(WaitForRx) ., now are
                  not (begin_infusion@u and (exists v~Item that
                                               v in
                                                  I[[begin_infusion::incomingBuffer::elements,u]])))
                                                   >>
S [504] first start;
        then accept AadlEvent via begin_infusion {
          @Assert{k=AssertKind::post; f="<< begin_infusion@now >>";} }
        then done;
Q [469] << RxOKAY() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::rxo`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pbrok

Rate_Controller.i: <<M(CheckPBR) and x>> A <<M(RxApproved)>> for pbrok: CheckPBR-[x]->RxApproved{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [469] << RxOKAY()
           and ((realOf(I[[patient_bolus_rate::itm::value,now]]) > 0)
               and (realOf(I[[square_bolus_rate::itm::value,now]]) > 0)) >>
S [522] first start;
        then assign pb_duration := vtbi.itm.value / patient_bolus_rate.itm.value {
          @Assert{k=AssertKind::post; f="<< RxOKAY() and PB_DURATION_A() and "+
            "realOf(I[[Rate_Controller::SQUARE_BOLUS_RATE,now]]) > 0 >>";} }
        then assign square_duration := vtbi.itm.value / square_bolus_rate.itm.value {
          @Assert{k=AssertKind::post; f="<< RxOKAY() and PB_DURATION_A() and "+
            "SQUARE_DURATION_A() >>";} }
        then done;
Q [471] << RxOKAY() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::pbrok`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::rxpri

Rate_Controller.i: <<M(RxApproved) and x>> A <<M(Priming)>> for rxpri: RxApproved-[x]->Priming{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [471] << (RxOKAY() and DURATIONS())
           and (begin_priming@now and (exists v~Item that
                                         v in I[[begin_priming::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(RxApproved) ., now are
                  not (begin_priming@u and (exists v~Item that
                                              v in I[[begin_priming::incomingBuffer::elements,u]])))
                                                  >>
S [537] first start;
        then accept AadlEvent via begin_priming {
          @Assert{k=AssertKind::post; f="<< RxOKAY() and DURATIONS() and begin_priming@now >>";} }
        then assign la := iPCA_Types::LastAction::StartPriming {
          @Assert{k=AssertKind::post; f="<< begin_priming@now and RxOKAY() and "+
            "I[[Rate_Controller::la,now]] = LastAction::StartPriming and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := iPCA_Properties::Prime_Rate {
          @Assert{k=AssertKind::post; f="<< RxOKAY() and DURATIONS() and PRIME_RATE() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< RxOKAY() and DURATIONS() and PRIME_RATE() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming {
          @Assert{k=AssertKind::post; f="<< RxOKAY() and DURATIONS() and PRIME_RATE() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [473] << PRIME_RATE() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::rxpri`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_end_priming

Rate_Controller.i: <<M(Priming) and x>> A <<M(WaitForStart)>> for prd_end_priming: Priming-[x]->WaitForStart{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [473] << (PRIME_RATE() and DURATIONS())
           and (end_priming@now and (exists v~Item that
                                       v in I[[end_priming::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(Priming) ., now are
                  not ((end_priming@u and (exists v~Item that
                                             v in I[[end_priming::incomingBuffer::elements,u]]))
                                                 or TimedOut({begin_priming},6.0,u))) >>
S [558] first start;
        then accept AadlEvent via end_priming {
          @Assert{k=AssertKind::post; f="<< PRIME_RATE() and DURATIONS() and end_priming@now "+
            ">>";} }
        then assign la := iPCA_Types::LastAction::EndPriming {
          @Assert{k=AssertKind::post; f="<< DURATIONS() and I[[Rate_Controller::la,now]] = "+
            "LastAction::EndPriming >>";} }
        then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [475] << HALT() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::prd_end_priming`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::prd_timeout

Rate_Controller.i: <<M(Priming) and x>> A <<M(WaitForStart)>> for prd_timeout: Priming-[x]->WaitForStart{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [473] << (PRIME_RATE() and DURATIONS())
           and TimedOut({begin_priming},6.0,now)
           and (forall u~Instant in birth(Priming) ., now are
                  not ((end_priming@u and (exists v~Item that
                                             v in I[[end_priming::incomingBuffer::elements,u]]))
                                                 or TimedOut({begin_priming},6.0,u))) >>
S [580] first start;
        then assign la := iPCA_Types::LastAction::EndPriming {
          @Assert{k=AssertKind::post; f="<< DURATIONS() and I[[Rate_Controller::la,now]] = "+
            "LastAction::EndPriming >>";} }
        then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [475] << HALT() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::prd_timeout`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pri

Rate_Controller.i: <<M(WaitForStart) and x>> A <<M(Priming)>> for pri: WaitForStart-[x]->Priming{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [599] first start;
        then accept AadlEvent via begin_priming {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and begin_priming@now >>";} }
        then assign la := iPCA_Types::LastAction::StartPriming {
          @Assert{k=AssertKind::post; f="<< begin_priming@now and DURATIONS() and "+
            "I[[Rate_Controller::la,now]] = LastAction::StartPriming >>";} }
        then assign infusion_flow_rate.itm.value := iPCA_Properties::Prime_Rate {
          @Assert{k=AssertKind::post; f="<< PRIME_RATE() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< PRIME_RATE() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Priming {
          @Assert{k=AssertKind::post; f="<< PRIME_RATE() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [473] << PRIME_RATE() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::pri`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::sap

Rate_Controller.i: <<M(WaitForStart) and x>> A <<M(PumpBasalRate)>> for sap: WaitForStart-[x]->PumpBasalRate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [620] first start;
        then accept AadlEvent via begin_infusion {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and begin_infusion@now >>";} }
        then assign la := iPCA_Types::LastAction::StartButton {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::StartButton and RxOKAY() and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := basal_rate.itm.value {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [477] << BASAL_RATE_A() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::sap`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::patient_button

Rate_Controller.i: <<M(PumpBasalRate) and x>> A <<M(PumpPatientButtonVTBI)>> for patient_button: PumpBasalRate-[x]->PumpPatientButtonVTBI{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [641] first start;
        then accept AadlEvent via patient_request_not_too_soon {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() and "+
            "patient_request_not_too_soon@now >>";} }
        then assign la := iPCA_Types::LastAction::PatientButton {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::PatientButton and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := patient_bolus_rate.itm.value {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Patient_Bolus {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [479] << PB_RATE() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::patient_button`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::vtbi_delivered

Rate_Controller.i: <<M(PumpPatientButtonVTBI) and x>> A <<M(PumpBasalRate)>> for vtbi_delivered: PumpPatientButtonVTBI-[x]->PumpBasalRate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [663] first start;
        then assign la := iPCA_Types::LastAction::ResumeBasal {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::ResumeBasal and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := basal_rate.itm.value {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [477] << BASAL_RATE_A() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::vtbi_delivered`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_bolus

Rate_Controller.i: <<M(PumpBasalRate) and x>> A <<M(PumpCCBRate)>> for square_bolus: PumpBasalRate-[x]->PumpCCBRate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [682] first start;
        then accept AadlEvent via cp_clinician_request_bolus {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() and "+
            "cp_clinician_request_bolus@now >>";} }
        then assign la := iPCA_Types::LastAction::StartSquareBolus {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::StartSquareBolus and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := square_bolus_rate.itm.value {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Clinician_Bolus {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [481] << CCB_RATE() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::square_bolus`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::square_delivered

Rate_Controller.i: <<M(PumpCCBRate) and x>> A <<M(PumpBasalRate)>> for square_delivered: PumpCCBRate-[x]->PumpBasalRate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [704] first start;
        then assign la := iPCA_Types::LastAction::ResumeBasal {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::ResumeBasal and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := basal_rate.itm.value {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [477] << BASAL_RATE_A() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::square_delivered`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square

Rate_Controller.i: <<M(PumpCCBRate) and x>> A <<M(ButtonDuringSquare)>> for pb_square: PumpCCBRate-[x]->ButtonDuringSquare{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [723] first start;
        then accept AadlEvent via patient_request_not_too_soon {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and DURATIONS() and "+
            "patient_request_not_too_soon@now >>";} }
        then assign la := iPCA_Types::LastAction::PatientButton {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::PatientButton and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := patient_bolus_rate.itm.value {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Patient_Bolus {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [483] << PB_RATE() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::pb_square`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::pb_square_delivered

Rate_Controller.i: <<M(ButtonDuringSquare) and x>> A <<M(PumpCCBRate)>> for pb_square_delivered: ButtonDuringSquare-[x]->PumpCCBRate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [745] first start;
        then assign la := iPCA_Types::LastAction::ResumeSquareBolus {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::ResumeSquareBolus and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := square_bolus_rate.itm.value {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Clinician_Bolus {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [481] << CCB_RATE() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::pb_square_delivered`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure

Rate_Controller.i: <<M(ButtonDuringSquare) and x>> A <<M(PumpingSuspended)>> for alarm_halt_ButtonDuringSquare_hw_detected_failure: ButtonDuringSquare-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [764] first start;
        then accept AadlEvent via hw_detected_failure {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and DURATIONS() and "+
            "hw_detected_failure@now >>";} }
        then assign la := iPCA_Types::LastAction::SafetyStopPump {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::SafetyStopPump and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [489] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_hw_detected_failure`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely

Rate_Controller.i: <<M(ButtonDuringSquare) and x>> A <<M(PumpingSuspended)>> for alarm_halt_ButtonDuringSquare_stop_pumping_completely: ButtonDuringSquare-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [786] first start;
        then accept AadlEvent via stop_pumping_completely {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and DURATIONS() and "+
            "stop_pumping_completely@now >>";} }
        then assign la := iPCA_Types::LastAction::SafetyStopPump {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::SafetyStopPump and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [489] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_ButtonDuringSquare_stop_pumping_completely`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure

Rate_Controller.i: <<M(PumpCCBRate) and x>> A <<M(PumpingSuspended)>> for alarm_halt_PumpCCBRate_hw_detected_failure: PumpCCBRate-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [808] first start;
        then accept AadlEvent via hw_detected_failure {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and DURATIONS() and "+
            "hw_detected_failure@now >>";} }
        then assign la := iPCA_Types::LastAction::SafetyStopPump {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::SafetyStopPump and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [489] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_hw_detected_failure`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely

Rate_Controller.i: <<M(PumpCCBRate) and x>> A <<M(PumpingSuspended)>> for alarm_halt_PumpCCBRate_stop_pumping_completely: PumpCCBRate-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [830] first start;
        then accept AadlEvent via stop_pumping_completely {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and DURATIONS() and "+
            "stop_pumping_completely@now >>";} }
        then assign la := iPCA_Types::LastAction::SafetyStopPump {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::SafetyStopPump and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [489] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpCCBRate_stop_pumping_completely`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure

Rate_Controller.i: <<M(PumpBasalRate) and x>> A <<M(PumpingSuspended)>> for alarm_halt_PumpBasalRate_hw_detected_failure: PumpBasalRate-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [852] first start;
        then accept AadlEvent via hw_detected_failure {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() and "+
            "hw_detected_failure@now >>";} }
        then assign la := iPCA_Types::LastAction::SafetyStopPump {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::SafetyStopPump and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [489] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_hw_detected_failure`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely

Rate_Controller.i: <<M(PumpBasalRate) and x>> A <<M(PumpingSuspended)>> for alarm_halt_PumpBasalRate_stop_pumping_completely: PumpBasalRate-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [874] first start;
        then accept AadlEvent via stop_pumping_completely {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() and "+
            "stop_pumping_completely@now >>";} }
        then assign la := iPCA_Types::LastAction::SafetyStopPump {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::SafetyStopPump and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [489] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpBasalRate_stop_pumping_completely`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure

Rate_Controller.i: <<M(PumpPatientButtonVTBI) and x>> A <<M(PumpingSuspended)>> for alarm_halt_PumpPatientButtonVTBI_hw_detected_failure: PumpPatientButtonVTBI-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [896] first start;
        then accept AadlEvent via hw_detected_failure {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and DURATIONS() and "+
            "hw_detected_failure@now >>";} }
        then assign la := iPCA_Types::LastAction::SafetyStopPump {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::SafetyStopPump and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [489] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_hw_detected_failure`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely

Rate_Controller.i: <<M(PumpPatientButtonVTBI) and x>> A <<M(PumpingSuspended)>> for alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely: PumpPatientButtonVTBI-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [918] first start;
        then accept AadlEvent via stop_pumping_completely {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and DURATIONS() and "+
            "stop_pumping_completely@now >>";} }
        then assign la := iPCA_Types::LastAction::SafetyStopPump {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
            "LastAction::SafetyStopPump and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
          @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [489] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpPatientButtonVTBI_stop_pumping_completely`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_ButtonDuringSquare

Rate_Controller.i: <<M(ButtonDuringSquare) and x>> A <<M(PumpKVORate)>> for alarm_kvo_ButtonDuringSquare: ButtonDuringSquare-[x]->PumpKVORate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [940] first start;
        then accept AadlEvent via pump_at_KVO_rate {
          @Assert{k=AssertKind::post; f="<< PB_RATE() and DURATIONS() and "+
            "pump_at_KVO_rate@now >>";} }
        then assign la := iPCA_Types::LastAction::KVOalarm {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOalarm "+
            "and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate {
          @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
          @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [485] << KVO_RATE() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_kvo_ButtonDuringSquare`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpCCBRate

Rate_Controller.i: <<M(PumpCCBRate) and x>> A <<M(PumpKVORate)>> for alarm_kvo_PumpCCBRate: PumpCCBRate-[x]->PumpKVORate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [962] first start;
        then accept AadlEvent via pump_at_KVO_rate {
          @Assert{k=AssertKind::post; f="<< CCB_RATE() and DURATIONS() and "+
            "pump_at_KVO_rate@now >>";} }
        then assign la := iPCA_Types::LastAction::KVOalarm {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOalarm "+
            "and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate {
          @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
          @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [485] << KVO_RATE() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpCCBRate`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpBasalRate

Rate_Controller.i: <<M(PumpBasalRate) and x>> A <<M(PumpKVORate)>> for alarm_kvo_PumpBasalRate: PumpBasalRate-[x]->PumpKVORate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [984] first start;
        then accept AadlEvent via pump_at_KVO_rate {
          @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() and "+
            "pump_at_KVO_rate@now >>";} }
        then assign la := iPCA_Types::LastAction::KVOalarm {
          @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOalarm "+
            "and DURATIONS() >>";} }
        then assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate {
          @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and RATE_OUT() >>";} }
        then send infusion_flow_rate.itm via infusion_flow_rate {
          @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() >>";} }
        then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
          @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and MODE_OUT() >>";} }
        then send Pumping_Mode.itm via Pumping_Mode;
        then done;
Q [485] << KVO_RATE() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpBasalRate`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI

Rate_Controller.i: <<M(PumpPatientButtonVTBI) and x>> A <<M(PumpKVORate)>> for alarm_kvo_PumpPatientButtonVTBI: PumpPatientButtonVTBI-[x]->PumpKVORate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1006] first start;
         then accept AadlEvent via pump_at_KVO_rate {
           @Assert{k=AssertKind::post; f="<< PB_RATE() and DURATIONS() and "+
             "pump_at_KVO_rate@now >>";} }
         then assign la := iPCA_Types::LastAction::KVOalarm {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOalarm "+
             "and DURATIONS() >>";} }
         then assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [485] << KVO_RATE() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpPatientButtonVTBI`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpBasalRate

Rate_Controller.i: <<M(PumpBasalRate) and x>> A <<M(WaitForStart)>> for stop_PumpBasalRate: PumpBasalRate-[x]->WaitForStart{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1028] first start;
         then accept AadlEvent via halt_infusion {
           @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() and "+
             "halt_infusion@now >>";} }
         then assign la := iPCA_Types::LastAction::StopButton {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::StopButton and DURATIONS() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [475] << HALT() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::stop_PumpBasalRate`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpPatientButtonVTBI

Rate_Controller.i: <<M(PumpPatientButtonVTBI) and x>> A <<M(WaitForStart)>> for stop_PumpPatientButtonVTBI: PumpPatientButtonVTBI-[x]->WaitForStart{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1050] first start;
         then accept AadlEvent via halt_infusion {
           @Assert{k=AssertKind::post; f="<< PB_RATE() and DURATIONS() and "+
             "halt_infusion@now >>";} }
         then assign la := iPCA_Types::LastAction::StopButton {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::StopButton and DURATIONS() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [475] << HALT() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::stop_PumpPatientButtonVTBI`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpCCBRate

Rate_Controller.i: <<M(PumpCCBRate) and x>> A <<M(WaitForStart)>> for stop_PumpCCBRate: PumpCCBRate-[x]->WaitForStart{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1072] first start;
         then accept AadlEvent via halt_infusion {
           @Assert{k=AssertKind::post; f="<< CCB_RATE() and DURATIONS() and "+
             "halt_infusion@now >>";} }
         then assign la := iPCA_Types::LastAction::StopButton {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::StopButton and DURATIONS() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [475] << HALT() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::stop_PumpCCBRate`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_ButtonDuringSquare

Rate_Controller.i: <<M(ButtonDuringSquare) and x>> A <<M(WaitForStart)>> for stop_ButtonDuringSquare: ButtonDuringSquare-[x]->WaitForStart{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1094] first start;
         then accept AadlEvent via halt_infusion {
           @Assert{k=AssertKind::post; f="<< PB_RATE() and DURATIONS() and "+
             "halt_infusion@now >>";} }
         then assign la := iPCA_Types::LastAction::StopButton {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::StopButton and DURATIONS() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [475] << HALT() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::stop_ButtonDuringSquare`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpKVORate

Rate_Controller.i: <<M(PumpKVORate) and x>> A <<M(PumpingSuspended)>> for stop_PumpKVORate: PumpKVORate-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [485] << (KVO_RATE() and DURATIONS())
           and (halt_infusion@now and (exists v~Item that
                                         v in I[[halt_infusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(PumpKVORate) ., now are
                  not (halt_infusion@u and (exists v~Item that
                                              v in I[[halt_infusion::incomingBuffer::elements,u]])))
                                                  >>
S [1116] first start;
         then accept AadlEvent via halt_infusion {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and "+
             "halt_infusion@now >>";} }
         then assign la := iPCA_Types::LastAction::StopButton {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::StopButton and DURATIONS() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [489] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::stop_PumpKVORate`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure

Rate_Controller.i: <<M(WaitForStart) and x>> A <<M(PumpingSuspended)>> for alarm_halt_WaitForStart_hw_detected_failure: WaitForStart-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1138] first start;
         then accept AadlEvent via hw_detected_failure {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and "+
             "hw_detected_failure@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::SafetyStopPump and DURATIONS() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [489] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_WaitForStart_hw_detected_failure`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely

Rate_Controller.i: <<M(WaitForStart) and x>> A <<M(PumpingSuspended)>> for alarm_halt_WaitForStart_stop_pumping_completely: WaitForStart-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1160] first start;
         then accept AadlEvent via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and "+
             "stop_pumping_completely@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::SafetyStopPump and DURATIONS() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [489] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_WaitForStart_stop_pumping_completely`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpBasalRate

Rate_Controller.i: <<M(PumpBasalRate) and x>> A <<M(PumpNetworkKVORate)>> for network_kvo_PumpBasalRate: PumpBasalRate-[x]->PumpNetworkKVORate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1182] first start;
         then accept AadlEvent via network_KVO_rate {
           @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() and "+
             "network_KVO_rate@now >>";} }
         then assign la := iPCA_Types::LastAction::KVOcommand {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOcommand "+
             "and DURATIONS() >>";} }
         then assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [487] << KVO_RATE() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::network_kvo_PumpBasalRate`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpPatientButtonVTBI

Rate_Controller.i: <<M(PumpPatientButtonVTBI) and x>> A <<M(PumpNetworkKVORate)>> for network_kvo_PumpPatientButtonVTBI: PumpPatientButtonVTBI-[x]->PumpNetworkKVORate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1204] first start;
         then accept AadlEvent via network_KVO_rate {
           @Assert{k=AssertKind::post; f="<< PB_RATE() and DURATIONS() and "+
             "network_KVO_rate@now >>";} }
         then assign la := iPCA_Types::LastAction::KVOcommand {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOcommand "+
             "and DURATIONS() >>";} }
         then assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [487] << KVO_RATE() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::network_kvo_PumpPatientButtonVTBI`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_PumpCCBRate

Rate_Controller.i: <<M(PumpCCBRate) and x>> A <<M(PumpNetworkKVORate)>> for network_kvo_PumpCCBRate: PumpCCBRate-[x]->PumpNetworkKVORate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1226] first start;
         then accept AadlEvent via network_KVO_rate {
           @Assert{k=AssertKind::post; f="<< CCB_RATE() and DURATIONS() and "+
             "network_KVO_rate@now >>";} }
         then assign la := iPCA_Types::LastAction::KVOcommand {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOcommand "+
             "and DURATIONS() >>";} }
         then assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [487] << KVO_RATE() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::network_kvo_PumpCCBRate`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::network_kvo_ButtonDuringSquare

Rate_Controller.i: <<M(ButtonDuringSquare) and x>> A <<M(PumpNetworkKVORate)>> for network_kvo_ButtonDuringSquare: ButtonDuringSquare-[x]->PumpNetworkKVORate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1248] first start;
         then accept AadlEvent via network_KVO_rate {
           @Assert{k=AssertKind::post; f="<< PB_RATE() and DURATIONS() and "+
             "network_KVO_rate@now >>";} }
         then assign la := iPCA_Types::LastAction::KVOcommand {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOcommand "+
             "and DURATIONS() >>";} }
         then assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [487] << KVO_RATE() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::network_kvo_ButtonDuringSquare`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::resume_network_kvo

Rate_Controller.i: <<M(PumpNetworkKVORate) and x>> A <<M(PumpBasalRate)>> for resume_network_kvo: PumpNetworkKVORate-[x]->PumpBasalRate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1270] first start;
         then accept AadlEvent via begin_infusion {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and begin_infusion@now >>";} }
         then assign la := iPCA_Types::LastAction::StartButton {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::StartButton and RxOKAY() and DURATIONS() >>";} }
         then assign infusion_flow_rate.itm.value := basal_rate.itm.value {
           @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Basal {
           @Assert{k=AssertKind::post; f="<< BASAL_RATE_A() and DURATIONS() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [477] << BASAL_RATE_A() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::resume_network_kvo`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_kvo_PumpNetworkKVORate

Rate_Controller.i: <<M(PumpNetworkKVORate) and x>> A <<M(PumpKVORate)>> for alarm_kvo_PumpNetworkKVORate: PumpNetworkKVORate-[x]->PumpKVORate{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1291] first start;
         then accept AadlEvent via pump_at_KVO_rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and "+
             "pump_at_KVO_rate@now >>";} }
         then assign la := iPCA_Types::LastAction::KVOalarm {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = LastAction::KVOalarm "+
             "and DURATIONS() >>";} }
         then assign infusion_flow_rate.itm.value := iPCA_Properties::KVO_Rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::KVO {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [485] << KVO_RATE() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_kvo_PumpNetworkKVORate`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure

Rate_Controller.i: <<M(PumpNetworkKVORate) and x>> A <<M(PumpingSuspended)>> for alarm_halt_PumpNetworkKVORate_hw_detected_failure: PumpNetworkKVORate-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1313] first start;
         then accept AadlEvent via hw_detected_failure {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and "+
             "hw_detected_failure@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::SafetyStopPump and DURATIONS() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [489] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpNetworkKVORate_hw_detected_failure`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely

Rate_Controller.i: <<M(PumpNetworkKVORate) and x>> A <<M(PumpingSuspended)>> for alarm_halt_PumpNetworkKVORate_stop_pumping_completely: PumpNetworkKVORate-[x]->PumpingSuspended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1335] first start;
         then accept AadlEvent via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and "+
             "stop_pumping_completely@now >>";} }
         then assign la := iPCA_Types::LastAction::SafetyStopPump {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::SafetyStopPump and DURATIONS() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [489] << HALT() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::alarm_halt_PumpNetworkKVORate_stop_pumping_completely`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Rate_Controller.i::stop_PumpNetworkKVORate

Rate_Controller.i: <<M(PumpNetworkKVORate) and x>> A <<M(WaitForStart)>> for stop_PumpNetworkKVORate: PumpNetworkKVORate-[x]->WaitForStart{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1357] first start;
         then accept AadlEvent via halt_infusion {
           @Assert{k=AssertKind::post; f="<< KVO_RATE() and DURATIONS() and "+
             "halt_infusion@now >>";} }
         then assign la := iPCA_Types::LastAction::StopButton {
           @Assert{k=AssertKind::post; f="<< I[[Rate_Controller::la,now]] = "+
             "LastAction::StopButton and DURATIONS() >>";} }
         then assign infusion_flow_rate.itm.value := 0.0 [SI::mL/SI::h] {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and RATE_OUT() >>";} }
         then send infusion_flow_rate.itm via infusion_flow_rate {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() >>";} }
         then assign Pumping_Mode.itm.value := iPCA_Types::PumpingMode::Off {
           @Assert{k=AssertKind::post; f="<< HALT() and DURATIONS() and MODE_OUT() >>";} }
         then send Pumping_Mode.itm via Pumping_Mode;
         then done;
Q [475] << HALT() and DURATIONS() >>
```

Reduced in `PCA_1` (its obligations derived from `Rate_Controller.i::stop_PumpNetworkKVORate`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PCA_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end PCA_0.Rate_Controller.i
