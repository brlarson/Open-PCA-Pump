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
P [2577] << true >>
S [2577] ->
Q [2600] << (I[[pumping_mode::itm::value,now]] = PumpingMode::Basal)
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
P [2581] << true >>
S [2581] ->
Q [2678] << (I[[pumping_mode::itm::value,now]] = PumpingMode::Basal)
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
P [2590] << (cp_clinician_request_bolus@now and (exists v~Item that
                  v in I[[cp_clinician_request_bolus::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(ready) ., now are
                   not (cp_clinician_request_bolus@u and (exists v~Item that
                         v in I[[cp_clinician_request_bolus::incomingBuffer::elements,u]]))) >>
S [2595] accept AadlEvent via cp_clinician_request_bolus
Q [2577] << true >>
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
P [2600] << I[[pumping_mode::itm::value,now]] = PumpingMode::Basal >>
S [2605] assign display_message.itm.value := iPCA_Types::Message::Scan_Badge
Q [2606] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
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
P [2606] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [2608] send display_message.itm via display_message
Q [2609] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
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
P [2609] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [2611] send new AadlEvent() via do_scan
Q [2578] << true >>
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
P [2621] << (scan_done@now and (exists v~Item that
                                  v in I[[scan_done::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(scanning) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({do_scan},180.0,u)
                                                or (stop_button_pressed@u and (exists v~Item that
                                                      v in
                                            I[[stop_button_pressed::incomingBuffer::elements,u]]))))
                                                          >>
S [2626] accept AadlEvent via scan_done
Q [2627] << scan_done@now >>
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
P [2627] << scan_done@now >>
S [2628] send new AadlEvent() via authenticate_clinician
Q [2579] << true >>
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
P [2633] << (authentication_pass@now and (exists v~Item that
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
S [2638] accept AadlEvent via authentication_pass
Q [2639] << authentication_pass@now >>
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
P [2639] << authentication_pass@now >>
S [2640] assign display_message.itm.value := iPCA_Types::Message::Press_Start_To_Begin_Bolus
Q [2641] << I[[display_message::itm::value,now]] = Message::Press_Start_To_Begin_Bolus >>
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
P [2641] << I[[display_message::itm::value,now]] = Message::Press_Start_To_Begin_Bolus >>
S [2643] send display_message.itm via display_message
Q [2580] << true >>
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
P [2648] << (authentication_fail@now and (exists v~Item that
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
S [2653] accept AadlEvent via authentication_fail
Q [2654] << authentication_fail@now >>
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
P [2654] << authentication_fail@now >>
S [2655] assign display_message.itm.value := iPCA_Types::Message::Clinician_Not_Authenticated
Q [2656] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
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
P [2656] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
S [2658] send display_message.itm via display_message
Q [2576] << true >>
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
P [2663] << (start_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(authenticated) ., now are
                   not ((start_button_pressed@u and (exists v~Item that
                         v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                             or TimedOut({authentication_pass},180.0,u)
                             or (stop_button_pressed@u and (exists v~Item that
                                   v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [2668] accept AadlEvent via start_button_pressed
Q [2669] << start_button_pressed@now >>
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
P [2669] << start_button_pressed@now >>
S [2670] assign display_message.itm.value := iPCA_Types::Message::No_Message
Q [2671] << I[[display_message::itm::value,now]] = Message::No_Message >>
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
P [2671] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [2673] send display_message.itm via display_message
Q [2581] << true >>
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
P [2678] << I[[pumping_mode::itm::value,now]] = PumpingMode::Basal >>
S [2683] send new AadlEvent() via clinician_request_bolus
Q [2576] << true >>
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
P [2693] << TimedOut({authentication_pass},180.0,now)
            and (forall u~Instant in birth(authenticated) ., now are
                   not ((start_button_pressed@u and (exists v~Item that
                         v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                             or TimedOut({authentication_pass},180.0,u)
                             or (stop_button_pressed@u and (exists v~Item that
                                   v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [2698] send new AadlEvent() via long_pause
Q [2699] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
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
P [2699] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [2700] assign display_message.itm.value := iPCA_Types::Message::Inactivity_Timeout
Q [2701] << I[[display_message::itm::value,now]] = Message::Inactivity_Timeout >>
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
P [2701] << I[[display_message::itm::value,now]] = Message::Inactivity_Timeout >>
S [2703] send display_message.itm via display_message
Q [2582] << true >>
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
P [2708] << TimedOut({long_pause},3.0,now)
            and (forall u~Instant in birth(timed_out) ., now are
                   not TimedOut({long_pause},3.0,u)) >>
S [2713] assign display_message.itm.value := iPCA_Types::Message::No_Message
Q [2714] << I[[display_message::itm::value,now]] = Message::No_Message >>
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
P [2714] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [2716] send display_message.itm via display_message
Q [2576] << true >>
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
P [2721] << TimedOut({do_scan},180.0,now)
            and (forall u~Instant in birth(scanning) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({do_scan},180.0,u)
                                                or (stop_button_pressed@u and (exists v~Item that
                                                      v in
                                            I[[stop_button_pressed::incomingBuffer::elements,u]]))))
                                                          >>
S [2726] assign display_message.itm.value := iPCA_Types::Message::No_Message
Q [2727] << I[[display_message::itm::value,now]] = Message::No_Message >>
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
P [2727] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [2729] send display_message.itm via display_message
Q [2576] << true >>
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
P [2734] << TimedOut({authenticate_clinician},180.0,now)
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
S [2739] assign display_message.itm.value := iPCA_Types::Message::No_Message
Q [2740] << I[[display_message::itm::value,now]] = Message::No_Message >>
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
P [2740] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [2742] send display_message.itm via display_message
Q [2576] << true >>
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
P [2747] << (stop_button_pressed@now and (exists v~Item that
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
S [2752] accept AadlEvent via stop_button_pressed
Q [2576] << true >>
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
P [2757] << (stop_button_pressed@now and (exists v~Item that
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
S [2762] accept AadlEvent via stop_button_pressed
Q [2576] << true >>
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
P [2767] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(authenticated) ., now are
                   not ((start_button_pressed@u and (exists v~Item that
                         v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                             or TimedOut({authentication_pass},180.0,u)
                             or (stop_button_pressed@u and (exists v~Item that
                                   v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [2772] accept AadlEvent via stop_button_pressed
Q [2576] << true >>
```

Reduced in `CBA_2` (its obligations derived from `Clinician_Bolus_Authorizer.i::stop_authenticated.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `CBA_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end CBA_1.Clinician_Bolus_Authorizer.i
