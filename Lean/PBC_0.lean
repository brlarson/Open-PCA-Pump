import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# PBC_0:  verification conditions of ../iPCA_Operation_Threads.sysml, ../BLESS_Types.sysml, ../Physical_Types.sysml, ../Platform/Abstract_Devices.sysml, ../Platform/Buses.sysml, ../Platform/CPAL.sysml, ../Platform/Communications.sysml, ../Platform/Device_Drivers.sysml, ../Platform/Feature_Groups.sysml, ../Platform/Functional.sysml, ../Platform/Hardware.sysml, ../Platform/Human_Machine_Interface.sysml, ../Platform/Logging.sysml, ../Platform/Operation.sysml, ../Platform/Peripherals.sysml, ../Platform/Platform.sysml, ../Platform/Platform_Properties.sysml, ../Platform/Safety.sysml, ../Platform/Security.sysml, ../Platform/Separation.sysml, ../Platform/Services.sysml, ../Platform/Storage_Services.sysml, ../iPCA_Assertions.sysml, ../iPCA_Boss.sysml, ../iPCA_Buses.sysml, ../iPCA_Communication.sysml, ../iPCA_Context.sysml, ../iPCA_Control_Panel.sysml, ../iPCA_Drug_Library.sysml, ../iPCA_Feature_Groups.sysml, ../iPCA_HMI.sysml, ../iPCA_Hardware.sysml, ../iPCA_Hazard_Sets.sysml, ../iPCA_Medical_Device.sysml, ../iPCA_Operation.sysml, ../iPCA_Peripherals.sysml, ../iPCA_Power.sysml, ../iPCA_Properties.sysml, ../iPCA_Safety.sysml, ../iPCA_Security.sysml, ../iPCA_Services.sysml, ../iPCA_Types.sysml

Generated from `PBC_0.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace PBC_0.Patient_Bolus_Checker.i

/-- Patient_Bolus_Checker.i: <<M(run)>> -> <<I>> from invariant I when complete state run has Assertion <<M(run)>> in its definition.

`P implies Q` at every instant `now`.

```
P [2487] << LPB() >>
S [2486] ->
Q [2412] << (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true
                implies
                (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
                and not (exists t~Instant that
                           seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
                               and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
                               and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
                               implies not (exists t~Instant that
                                              seconds(t) < seconds(now)
                                                  and PATIENT_REQUEST_NOT_TOO_SOON(t))) >>
``` -/
theorem run_invariant (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << run_invariant : patient_button_request~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (patient_button_request@x and not (exists t~Instant that seconds(x) -
      realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t) and seconds(t) < seconds(x)
      and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and ((patient_button_request@x
      and not (exists t~Instant that seconds(x) - realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Patient_Bolus_Checker::last_patient_bolus,now]] =
      I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]]) and (patient_button_request@now
      implies I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (patient_button_request@now implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true
      or I[[Patient_Bolus_Checker::bolus_allowed,now]] = false)
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[max_drug_per_hour::itm::value,now]]) = realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      and (realOf(I[[drug_in_last_hour::itm::value,now]]) = realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]])))
    implies
    ((((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies
      (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      implies not (exists t~Instant that seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t)))))
    implies
    ((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies
      (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      implies not (exists t~Instant that seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- M(run) is LPB() itself
  exact hP

/-- Patient_Bolus_Checker.i: Serban's Theorem:  disjunction of execute conditions leaving state check_last_bolus_time, <<M(check_last_bolus_time)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [2489] << LPB() and patient_button_request@now >>
S [2488] ->
Q [2514] << (((not (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true))
                or (seconds(now) - realOf(I[[minimum_time_between_bolus::itm::value,now]]) >
                seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])))
                and (realOf(I[[drug_in_last_hour::itm::value,now]]) +
                realOf(I[[vtbi::itm::value,now]]) <=
                realOf(I[[max_drug_per_hour::itm::value,now]])))
            or (((not (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true))
                or (seconds(now) - realOf(I[[minimum_time_between_bolus::itm::value,now]]) >
                seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])))
                and (realOf(I[[drug_in_last_hour::itm::value,now]]) +
                realOf(I[[vtbi::itm::value,now]]) > realOf(I[[max_drug_per_hour::itm::value,now]])))
            or ((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true)
                and (seconds(now) - realOf(I[[minimum_time_between_bolus::itm::value,now]]) <=
                seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]))) >>
``` -/
theorem check_last_bolus_time_serban (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) :
    holds (cond% << check_last_bolus_time_serban : patient_button_request~Occurrence :
    ((forall x~Instant are ((PATIENT_REQUEST_NOT_TOO_SOON(x) implies
      (patient_button_request@x and not (exists t~Instant that seconds(x) -
      realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) < seconds(t) and seconds(t) < seconds(x)
      and PATIENT_REQUEST_NOT_TOO_SOON(t)))) and ((patient_button_request@x
      and not (exists t~Instant that seconds(x) - realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,x]]) <
      seconds(t) and seconds(t) < seconds(x) and PATIENT_REQUEST_NOT_TOO_SOON(t)))
      implies PATIENT_REQUEST_NOT_TOO_SOON(x)))) and (I[[Patient_Bolus_Checker::last_patient_bolus,now]] =
      I[[iPCA_Assertions::LAST_PATIENT_BOLUS,now]]) and (patient_button_request@now
      implies I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] =
      I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,instant(seconds(now))]])
      and (patient_button_request@now implies (I[[iPCA_Assertions::PATIENT_BUTTON_REQUEST,now]] = true))
      and (I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]] = I[[minimum_time_between_bolus::itm::value,now]])
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true
      or I[[Patient_Bolus_Checker::bolus_allowed,now]] = false)
      and (realOf(I[[minimum_time_between_bolus::itm::value,now]]) =
      realOf(I[[iPCA_Assertions::MINIMUM_TIME_BETWEEN_BOLUS,now]]))
      and (realOf(I[[vtbi::itm::value,now]]) = realOf(I[[iPCA_Assertions::PRESCRIBED_VTBI,now]]))
      and (realOf(I[[max_drug_per_hour::itm::value,now]]) = realOf(I[[iPCA_Assertions::MAX_DRUG_PER_HOUR,now]]))
      and (realOf(I[[drug_in_last_hour::itm::value,now]]) = realOf(I[[iPCA_Assertions::DRUG_IN_LAST_HOUR,now]])))
    implies
    ((((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true implies
      (PATIENT_REQUEST_NOT_TOO_SOON(I[[Patient_Bolus_Checker::last_patient_bolus,now]])
      and not (exists t~Instant that seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]) < seconds(t)
      and seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and (I[[Patient_Bolus_Checker::bolus_allowed,now]] = false
      implies not (exists t~Instant that seconds(t) < seconds(now) and PATIENT_REQUEST_NOT_TOO_SOON(t))))
      and patient_button_request@now)
    implies
    ((((not (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true))
      or (seconds(now) - realOf(I[[minimum_time_between_bolus::itm::value,now]]) >
      seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])))
      and (realOf(I[[drug_in_last_hour::itm::value,now]]) + realOf(I[[vtbi::itm::value,now]]) <=
      realOf(I[[max_drug_per_hour::itm::value,now]]))) or (((not (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true))
      or (seconds(now) - realOf(I[[minimum_time_between_bolus::itm::value,now]]) >
      seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])))
      and (realOf(I[[drug_in_last_hour::itm::value,now]]) + realOf(I[[vtbi::itm::value,now]]) >
      realOf(I[[max_drug_per_hour::itm::value,now]]))) or ((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true)
      and (seconds(now) - realOf(I[[minimum_time_between_bolus::itm::value,now]]) <=
      seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]))))) >>) := by
  simp only [holds, id]; intros
  -- the two guards are complementary:  either no bolus was allowed yet, or one was, and the
  -- minimum time since it has passed or not
  have key : ∀ (C : Prop) (a b : ℝ), (¬ C ∨ b < a) ∨ (C ∧ a ≤ b) := by
    intro C a b
    rcases lt_or_ge b a with h | h
    · exact Or.inl (Or.inr h)
    · by_cases hC : C
      · exact Or.inr ⟨hC, h⟩
      · exact Or.inl (Or.inl hC)
  -- and the bolus would pass the hourly limit, or would not
  have key2 : ∀ (p q : Prop) (x y : ℝ), p ∨ q → (p ∧ x ≤ y) ∨ (p ∧ y < x) ∨ q := by
    intro p q x y h
    rcases h with h | h
    · rcases le_or_gt x y with hx | hx
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr (Or.inl ⟨h, hx⟩)
    · exact Or.inr (Or.inr h)
  exact key2 _ _ _ _ (key _ _ _)

/-! ### Patient_Bolus_Checker.i::go

Patient_Bolus_Checker.i: <<M(powerOn) and x>> A <<M(run)>> for go: powerOn-[x]->run{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2485] << seconds(now) = 0 >>
S [2497] first start;
         then assign bolus_allowed := false;
         then done;
Q [2487] << LPB() >>
```

Reduced in `PBC_1` (its obligations derived from `Patient_Bolus_Checker.i::go`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PBC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Patient_Bolus_Checker.i::button

Patient_Bolus_Checker.i: <<M(run) and x>> A <<M(check_last_bolus_time)>> for button: run-[x]->check_last_bolus_time{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2487] << LPB()
            and (patient_button_request@now and (exists v~Item that
                  v in I[[patient_button_request::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(run) ., now are
                   not ((patient_button_request@u and (exists v~Item that
                         v in I[[patient_button_request::incomingBuffer::elements,u]]))
                             or (quit@u and (exists v~Item that
                                               v in I[[quit::incomingBuffer::elements,u]])))) >>
S [2507] first start;
         then accept AadlEvent via patient_button_request {
           @Assert{k=AssertKind::post; f="<< LPB() and patient_button_request@now >>";} }
         then done;
Q [2489] << LPB() and patient_button_request@now >>
```

Reduced in `PBC_1` (its obligations derived from `Patient_Bolus_Checker.i::button`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PBC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Patient_Bolus_Checker.i::nottoosoon

Patient_Bolus_Checker.i: <<M(check_last_bolus_time) and x>> A <<M(run)>> for nottoosoon: check_last_bolus_time-[x]->run{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2489] << (LPB() and patient_button_request@now)
            and (((not (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true))
                or (seconds(now) - realOf(I[[minimum_time_between_bolus::itm::value,now]]) >
                seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])))
                and (realOf(I[[drug_in_last_hour::itm::value,now]]) +
                realOf(I[[vtbi::itm::value,now]]) <=
                realOf(I[[max_drug_per_hour::itm::value,now]]))) >>
S [2521] first start;
         then send new AadlEvent() via patient_request_not_too_soon {
           @Assert{k=AssertKind::pre; f="<< LPB() and patient_button_request@now and "+
             "(I[[Patient_Bolus_Checker::bolus_allowed,now]] = false or "+
             "seconds(now) - "+
             "realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]]) > "+
             "seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])) and "+
             "not BOLUS_PASSES_MAX_DRUG_PER_HOUR() >>";}
           @Assert{k=AssertKind::post; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) >>";} }
         then assign last_patient_bolus := localClock.currentTime {
           @Assert{k=AssertKind::post; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) and "+
             "I[[Patient_Bolus_Checker::last_patient_bolus,now]] = now >>";} }
         then assign bolus_allowed := true {
           @Assert{k=AssertKind::post; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) and "+
             "I[[Patient_Bolus_Checker::last_patient_bolus,now]] = now and "+
             "I[[Patient_Bolus_Checker::bolus_allowed,now]] = true >>";} }
         then done;
Q [2487] << LPB() >>
```

Reduced in `PBC_1` (its obligations derived from `Patient_Bolus_Checker.i::nottoosoon`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PBC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Patient_Bolus_Checker.i::overlimit

Patient_Bolus_Checker.i: <<M(check_last_bolus_time) and x>> A <<M(run)>> for overlimit: check_last_bolus_time-[x]->run{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2489] << (LPB() and patient_button_request@now)
            and (((not (I[[Patient_Bolus_Checker::bolus_allowed,now]] = true))
                or (seconds(now) - realOf(I[[minimum_time_between_bolus::itm::value,now]]) >
                seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])))
                and (realOf(I[[drug_in_last_hour::itm::value,now]]) +
                realOf(I[[vtbi::itm::value,now]]) > realOf(I[[max_drug_per_hour::itm::value,now]])))
                >>
S [2548] first start;
         then send new AadlEvent() via bolus_withheld {
           @Assert{k=AssertKind::pre; f="<< LPB() and patient_button_request@now and "+
             "(I[[Patient_Bolus_Checker::bolus_allowed,now]] = false or "+
             "seconds(now) - "+
             "realOf(I[[Patient_Bolus_Checker::MINIMUM_TIME_BETWEEN_BOLUS,now]]) > "+
             "seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]])) and "+
             "BOLUS_PASSES_MAX_DRUG_PER_HOUR() >>";}
           @Assert{k=AssertKind::post; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) >>";} }
         then assign last_patient_bolus := localClock.currentTime {
           @Assert{k=AssertKind::post; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) and "+
             "I[[Patient_Bolus_Checker::last_patient_bolus,now]] = now >>";} }
         then assign bolus_allowed := true {
           @Assert{k=AssertKind::post; f="<< PATIENT_REQUEST_NOT_TOO_SOON(now) and "+
             "I[[Patient_Bolus_Checker::last_patient_bolus,now]] = now and "+
             "I[[Patient_Bolus_Checker::bolus_allowed,now]] = true >>";} }
         then done;
Q [2487] << LPB() >>
```

Reduced in `PBC_1` (its obligations derived from `Patient_Bolus_Checker.i::overlimit`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PBC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Patient_Bolus_Checker.i::toosoon

Patient_Bolus_Checker.i: <<M(check_last_bolus_time) and x>> A <<M(run)>> for toosoon: check_last_bolus_time-[x]->run{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2489] << (LPB() and patient_button_request@now)
            and ((I[[Patient_Bolus_Checker::bolus_allowed,now]] = true)
                and (seconds(now) - realOf(I[[minimum_time_between_bolus::itm::value,now]]) <=
                seconds(I[[Patient_Bolus_Checker::last_patient_bolus,now]]))) >>
S [2574] first start;
         then send new AadlEvent() via patient_request_too_soon;
         then done;
Q [2487] << LPB() >>
```

Reduced in `PBC_1` (its obligations derived from `Patient_Bolus_Checker.i::toosoon`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PBC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Patient_Bolus_Checker.i::quit_run

Patient_Bolus_Checker.i: <<M(run) and x>> A <<M(done_)>> for quit_run: run-[x]->done_{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2487] << LPB()
            and (quit@now and (exists v~Item that
                                 v in I[[quit::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(run) ., now are
                   not ((patient_button_request@u and (exists v~Item that
                         v in I[[patient_button_request::incomingBuffer::elements,u]]))
                             or (quit@u and (exists v~Item that
                                               v in I[[quit::incomingBuffer::elements,u]])))) >>
S [2584] first start;
         then accept AadlEvent via quit {
           @Assert{k=AssertKind::post; f="<< LPB() and quit@now >>";} }
         then done;
Q [2490] << true >>
```

Reduced in `PBC_1` (its obligations derived from `Patient_Bolus_Checker.i::quit_run`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PBC_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end PBC_0.Patient_Bolus_Checker.i
