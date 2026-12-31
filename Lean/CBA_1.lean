import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# CBA_1:  CBA_0.po with successions reduced

Generated from `CBA_1.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace CBA_1.Clinician_Bolus_Authorizer.i

/-- Clinician_Bolus_Authorizer.i: Serban's Theorem:  disjunction of execute conditions leaving state requested, <<M(requested)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [2617] << true >>
S [2617] ->
Q [2640] << (I[[pumping_mode::itm::value,now]] = PumpingMode::Basal)
            or (not (I[[pumping_mode::itm::value,now]] = PumpingMode::Basal)) >>
``` -/
theorem requested_serban : holds (cond% << requested_serban : authentication_pass~Occurrence :
    ((TimedOut({authentication_pass},180.0,now) implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
      and (I[[pumping_mode::itm::value,now]] = (if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal)))
    implies
    ((I[[pumping_mode::itm::value,now]] = PumpingMode::Basal) or
      (not (I[[pumping_mode::itm::value,now]] = PumpingMode::Basal))) >>) := by
  simp only [holds, id]; intros
  exact Classical.em _

/-- Clinician_Bolus_Authorizer.i: Serban's Theorem:  disjunction of execute conditions leaving state started, <<M(started)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [2621] << true >>
S [2621] ->
Q [2718] << (I[[pumping_mode::itm::value,now]] = PumpingMode::Basal)
            or (not (I[[pumping_mode::itm::value,now]] = PumpingMode::Basal)) >>
``` -/
theorem started_serban : holds (cond% << started_serban : authentication_pass~Occurrence :
    ((TimedOut({authentication_pass},180.0,now) implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
      and (I[[pumping_mode::itm::value,now]] = (if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::SafetyStopPump
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StopButton
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::EndPriming) then PumpingMode::Off
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOcommand
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::KVOalarm
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::TooMuchJuice) then PumpingMode::KVO
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::PatientButton) then PumpingMode::Patient_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartSquareBolus
      or I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::ResumeSquareBolus) then PumpingMode::Clinician_Bolus
      else if (I[[iPCA_Assertions::LAST_ACTION_A,now]] = LastAction::StartPriming) then PumpingMode::Priming
      else PumpingMode::Basal)))
    implies
    ((I[[pumping_mode::itm::value,now]] = PumpingMode::Basal) or
      (not (I[[pumping_mode::itm::value,now]] = PumpingMode::Basal))) >>) := by
  simp only [holds, id]; intros
  exact Classical.em _

/-! ### Clinician_Bolus_Authorizer.i::request.1

Clinician_Bolus_Authorizer.i: <<P>> S1 <<Q>> in sequential composition for request

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::request
By: reduce succession
P [2630] << (cp_clinician_request_bolus@now and (exists v~Item that
                  v in I[[cp_clinician_request_bolus::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(ready) ., now are
                   not (cp_clinician_request_bolus@u and (exists v~Item that
                         v in I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))) >>
S [2635] accept AadlEvent via cp_clinician_request_bolus
Q [2617] << true >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::request.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::scan.1

Clinician_Bolus_Authorizer.i: <<P>> S1 <<Q1>> in sequential composition for scan

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::scan
By: reduce succession
P [2640] << I[[pumping_mode::itm::value,now]] = PumpingMode::Basal >>
S [2645] assign display_message.itm.value := iPCA_Types::Message::Scan_Badge
Q [2646] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::scan.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::scan.2

Clinician_Bolus_Authorizer.i: <<Q1>> S2 <<Q2>> in sequential composition for scan

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::scan
By: reduce succession
P [2646] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [2648] send display_message.itm via display_message
Q [2649] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::scan.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::scan.3

Clinician_Bolus_Authorizer.i: <<Q2>> S3 <<Q>> in sequential composition for scan

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::scan
By: reduce succession
P [2649] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [2651] send new AadlEvent() via do_scan
Q [2618] << true >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::scan.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::scanned.1

Clinician_Bolus_Authorizer.i: <<P>> S1 <<Q1>> in sequential composition for scanned

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::scanned
By: reduce succession
P [2661] << (scan_done@now and (exists v~Item that
                                  v in I[[scan_done::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(scanning) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({do_scan},180.0,u)
                                                or (stop_button_pressed@u and (exists v~Item that
                                                      v in
                                            I[[stop_button_pressed::incomingBuffer::elements,u]]))))
                                                          >>
S [2666] accept AadlEvent via scan_done
Q [2667] << scan_done@now >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::scanned.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::scanned.2

Clinician_Bolus_Authorizer.i: <<Q1>> S2 <<Q>> in sequential composition for scanned

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::scanned
By: reduce succession
P [2667] << scan_done@now >>
S [2668] send new AadlEvent() via authenticate_clinician
Q [2619] << true >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::scanned.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::pass.1

Clinician_Bolus_Authorizer.i: <<P>> S1 <<Q1>> in sequential composition for pass

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::pass
By: reduce succession
P [2673] << (authentication_pass@now and (exists v~Item that
                                            v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(authenticating) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (authentication_fail@u and (exists v~Item that
                                   v in I[[authentication_fail::incomingBuffer::elements,u]]))
                                       or TimedOut({authenticate_clinician},180.0,u)
                                       or (stop_button_pressed@u and (exists v~Item that
                                             v in
                                            I[[stop_button_pressed::incomingBuffer::elements,u]]))))
                                                 >>
S [2678] accept AadlEvent via authentication_pass
Q [2679] << authentication_pass@now >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::pass.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::pass.2

Clinician_Bolus_Authorizer.i: <<Q1>> S2 <<Q2>> in sequential composition for pass

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::pass
By: reduce succession
P [2679] << authentication_pass@now >>
S [2680] assign display_message.itm.value := iPCA_Types::Message::Press_Start_To_Begin_Bolus
Q [2681] << I[[display_message::itm::value,now]] = Message::Press_Start_To_Begin_Bolus >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::pass.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::pass.3

Clinician_Bolus_Authorizer.i: <<Q2>> S3 <<Q>> in sequential composition for pass

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::pass
By: reduce succession
P [2681] << I[[display_message::itm::value,now]] = Message::Press_Start_To_Begin_Bolus >>
S [2683] send display_message.itm via display_message
Q [2620] << true >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::pass.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::fail.1

Clinician_Bolus_Authorizer.i: <<P>> S1 <<Q1>> in sequential composition for fail

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::fail
By: reduce succession
P [2688] << (authentication_fail@now and (exists v~Item that
                                            v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(authenticating) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (authentication_fail@u and (exists v~Item that
                                   v in I[[authentication_fail::incomingBuffer::elements,u]]))
                                       or TimedOut({authenticate_clinician},180.0,u)
                                       or (stop_button_pressed@u and (exists v~Item that
                                             v in
                                            I[[stop_button_pressed::incomingBuffer::elements,u]]))))
                                                 >>
S [2693] accept AadlEvent via authentication_fail
Q [2694] << authentication_fail@now >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::fail.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::fail.2

Clinician_Bolus_Authorizer.i: <<Q1>> S2 <<Q2>> in sequential composition for fail

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::fail
By: reduce succession
P [2694] << authentication_fail@now >>
S [2695] assign display_message.itm.value := iPCA_Types::Message::Clinician_Not_Authenticated
Q [2696] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::fail.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::fail.3

Clinician_Bolus_Authorizer.i: <<Q2>> S3 <<Q>> in sequential composition for fail

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::fail
By: reduce succession
P [2696] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
S [2698] send display_message.itm via display_message
Q [2616] << true >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::fail.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::start_.1

Clinician_Bolus_Authorizer.i: <<P>> S1 <<Q1>> in sequential composition for start_

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::start_
By: reduce succession
P [2703] << (start_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(authenticated) ., now are
                   not ((start_button_pressed@u and (exists v~Item that
                         v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                             or TimedOut({authentication_pass},180.0,u)
                             or (stop_button_pressed@u and (exists v~Item that
                                   v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [2708] accept AadlEvent via start_button_pressed
Q [2709] << start_button_pressed@now >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::start_.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::start_.2

Clinician_Bolus_Authorizer.i: <<Q1>> S2 <<Q2>> in sequential composition for start_

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::start_
By: reduce succession
P [2709] << start_button_pressed@now >>
S [2710] assign display_message.itm.value := iPCA_Types::Message::No_Message
Q [2711] << I[[display_message::itm::value,now]] = Message::No_Message >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::start_.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::start_.3

Clinician_Bolus_Authorizer.i: <<Q2>> S3 <<Q>> in sequential composition for start_

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::start_
By: reduce succession
P [2711] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [2713] send display_message.itm via display_message
Q [2621] << true >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::start_.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::begin_bolus.1

Clinician_Bolus_Authorizer.i: <<P>> S1 <<Q>> in sequential composition for begin_bolus

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::begin_bolus
By: reduce succession
P [2718] << I[[pumping_mode::itm::value,now]] = PumpingMode::Basal >>
S [2723] send new AadlEvent() via clinician_request_bolus
Q [2616] << true >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::begin_bolus.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::stall.1

Clinician_Bolus_Authorizer.i: <<P>> S1 <<Q1>> in sequential composition for stall

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::stall
By: reduce succession
P [2733] << TimedOut({authentication_pass},180.0,now)
            and (forall u~Instant in birth(authenticated) ., now are
                   not ((start_button_pressed@u and (exists v~Item that
                         v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                             or TimedOut({authentication_pass},180.0,u)
                             or (stop_button_pressed@u and (exists v~Item that
                                   v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [2738] send new AadlEvent() via long_pause
Q [2739] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::stall.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::stall.2

Clinician_Bolus_Authorizer.i: <<Q1>> S2 <<Q2>> in sequential composition for stall

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::stall
By: reduce succession
P [2739] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [2740] assign display_message.itm.value := iPCA_Types::Message::Inactivity_Timeout
Q [2741] << I[[display_message::itm::value,now]] = Message::Inactivity_Timeout >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::stall.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::stall.3

Clinician_Bolus_Authorizer.i: <<Q2>> S3 <<Q>> in sequential composition for stall

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::stall
By: reduce succession
P [2741] << I[[display_message::itm::value,now]] = Message::Inactivity_Timeout >>
S [2743] send display_message.itm via display_message
Q [2622] << true >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::stall.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::displayed.1

Clinician_Bolus_Authorizer.i: <<P>> S1 <<Q1>> in sequential composition for displayed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::displayed
By: reduce succession
P [2748] << TimedOut({long_pause},3.0,now)
            and (forall u~Instant in birth(timed_out) ., now are
                   not TimedOut({long_pause},3.0,u)) >>
S [2753] assign display_message.itm.value := iPCA_Types::Message::No_Message
Q [2754] << I[[display_message::itm::value,now]] = Message::No_Message >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::displayed.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::displayed.2

Clinician_Bolus_Authorizer.i: <<Q1>> S2 <<Q>> in sequential composition for displayed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::displayed
By: reduce succession
P [2754] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [2756] send display_message.itm via display_message
Q [2616] << true >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::displayed.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::no_badge.1

Clinician_Bolus_Authorizer.i: <<P>> S1 <<Q1>> in sequential composition for no_badge

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::no_badge
By: reduce succession
P [2761] << TimedOut({do_scan},180.0,now)
            and (forall u~Instant in birth(scanning) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({do_scan},180.0,u)
                                                or (stop_button_pressed@u and (exists v~Item that
                                                      v in
                                            I[[stop_button_pressed::incomingBuffer::elements,u]]))))
                                                          >>
S [2766] assign display_message.itm.value := iPCA_Types::Message::No_Message
Q [2767] << I[[display_message::itm::value,now]] = Message::No_Message >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::no_badge.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::no_badge.2

Clinician_Bolus_Authorizer.i: <<Q1>> S2 <<Q>> in sequential composition for no_badge

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::no_badge
By: reduce succession
P [2767] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [2769] send display_message.itm via display_message
Q [2616] << true >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::no_badge.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::no_answer.1

Clinician_Bolus_Authorizer.i: <<P>> S1 <<Q1>> in sequential composition for no_answer

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::no_answer
By: reduce succession
P [2774] << TimedOut({authenticate_clinician},180.0,now)
            and (forall u~Instant in birth(authenticating) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (authentication_fail@u and (exists v~Item that
                                   v in I[[authentication_fail::incomingBuffer::elements,u]]))
                                       or TimedOut({authenticate_clinician},180.0,u)
                                       or (stop_button_pressed@u and (exists v~Item that
                                             v in
                                            I[[stop_button_pressed::incomingBuffer::elements,u]]))))
                                                 >>
S [2779] assign display_message.itm.value := iPCA_Types::Message::No_Message
Q [2780] << I[[display_message::itm::value,now]] = Message::No_Message >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::no_answer.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::no_answer.2

Clinician_Bolus_Authorizer.i: <<Q1>> S2 <<Q>> in sequential composition for no_answer

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::no_answer
By: reduce succession
P [2780] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [2782] send display_message.itm via display_message
Q [2616] << true >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::no_answer.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::stop_scanning.1

Clinician_Bolus_Authorizer.i: <<P>> S1 <<Q>> in sequential composition for stop_scanning

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::stop_scanning
By: reduce succession
P [2787] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(scanning) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({do_scan},180.0,u)
                                                or (stop_button_pressed@u and (exists v~Item that
                                                      v in
                                            I[[stop_button_pressed::incomingBuffer::elements,u]]))))
                                                          >>
S [2792] accept AadlEvent via stop_button_pressed
Q [2616] << true >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::stop_scanning.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::stop_authenticating.1

Clinician_Bolus_Authorizer.i: <<P>> S1 <<Q>> in sequential composition for stop_authenticating

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::stop_authenticating
By: reduce succession
P [2797] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(authenticating) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (authentication_fail@u and (exists v~Item that
                                   v in I[[authentication_fail::incomingBuffer::elements,u]]))
                                       or TimedOut({authenticate_clinician},180.0,u)
                                       or (stop_button_pressed@u and (exists v~Item that
                                             v in
                                            I[[stop_button_pressed::incomingBuffer::elements,u]]))))
                                                 >>
S [2802] accept AadlEvent via stop_button_pressed
Q [2616] << true >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::stop_authenticating.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Clinician_Bolus_Authorizer.i::stop_authenticated.1

Clinician_Bolus_Authorizer.i: <<P>> S1 <<Q>> in sequential composition for stop_authenticated

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Clinician_Bolus_Authorizer.i::stop_authenticated
By: reduce succession
P [2807] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(authenticated) ., now are
                   not ((start_button_pressed@u and (exists v~Item that
                         v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                             or TimedOut({authentication_pass},180.0,u)
                             or (stop_button_pressed@u and (exists v~Item that
                                   v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [2812] accept AadlEvent via stop_button_pressed
Q [2616] << true >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::stop_authenticated.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end CBA_1.Clinician_Bolus_Authorizer.i
