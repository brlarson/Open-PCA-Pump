import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# BT_1:  BT_0.po with successions reduced

Generated from `BT_1.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace BT_1.Boss_Thread.i

/-! ### Boss_Thread.i::UC1_1.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_1
By: reduce succession
P [258] << true >>
S [262] assign display_message.itm.value := iPCA_Types::Message::No_Message
Q [263] << I[[display_message::itm::value,now]] = Message::No_Message >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_1.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_1
By: reduce succession
P [263] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [264] send display_message.itm via display_message
Q [265] << I[[display_message::itm::value,now]] = Message::No_Message >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_1.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC1_1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_1
By: reduce succession
P [265] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [266] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [267] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_1.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_1.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for UC1_1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_1
By: reduce succession
P [267] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [268] send sound_type.itm via sound_type
Q [269] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_1.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_1.5

Boss_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for UC1_1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_1
By: reduce succession
P [269] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [270] assign vial_loaded.itm.value := false
Q [271] << I[[vial_loaded::itm::value,now]] = false >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_1.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_1.6

Boss_Thread.i: <<Q5>> S6 <<Q6>> in sequential composition for UC1_1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_1
By: reduce succession
P [271] << I[[vial_loaded::itm::value,now]] = false >>
S [272] send vial_loaded.itm via vial_loaded
Q [273] << I[[vial_loaded::itm::value,now]] = false >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_1.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_1.7

Boss_Thread.i: <<Q6>> S7 <<Q7>> in sequential composition for UC1_1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_1
By: reduce succession
P [273] << I[[vial_loaded::itm::value,now]] = false >>
S [274] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Power_On)
Q [276] << I[[log_event::itm::value::what,now]] = LoggedEvent::Power_On >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_1.7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_1.8

Boss_Thread.i: <<Q7>> S8 <<Q>> in sequential composition for UC1_1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_1
By: reduce succession
P [276] << I[[log_event::itm::value::what,now]] = LoggedEvent::Power_On >>
S [277] send log_event.itm via log_event
Q [205] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_1.8`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4
By: reduce succession
P [282] << (post_fail@now and (exists v~Item that
                                 v in I[[post_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [287] accept AadlEvent via post_fail
Q [288] << post_fail@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC4.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4
By: reduce succession
P [288] << post_fail@now >>
S [289] assign display_message.itm.value := iPCA_Types::Message::POST_failure
Q [290] << I[[display_message::itm::value,now]] = Message::POST_failure >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC4.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for EC4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4
By: reduce succession
P [290] << I[[display_message::itm::value,now]] = Message::POST_failure >>
S [291] send display_message.itm via display_message
Q [292] << I[[display_message::itm::value,now]] = Message::POST_failure >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC4.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for EC4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4
By: reduce succession
P [292] << I[[display_message::itm::value,now]] = Message::POST_failure >>
S [293] assign sound_type.itm.value := iPCA_Types::PcaSound::Beep
Q [294] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC4.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4.5

Boss_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for EC4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4
By: reduce succession
P [294] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [295] send sound_type.itm via sound_type
Q [296] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC4.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4.6

Boss_Thread.i: <<Q5>> S6 <<Q6>> in sequential composition for EC4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4
By: reduce succession
P [296] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [297] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::POST_Failed)
Q [299] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Failed >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC4.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4.7

Boss_Thread.i: <<Q6>> S7 <<Q>> in sequential composition for EC4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4
By: reduce succession
P [299] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Failed >>
S [300] send log_event.itm via log_event
Q [206] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC4.7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4a.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC4a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4a
By: reduce succession
P [305] << TimedOut({post_fail},2.0,now)
           and (forall u~Instant in birth(EC4_POST_fail) ., now are
                  not TimedOut({post_fail},2.0,u)) >>
S [310] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [311] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC4a.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4a.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC4a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4a
By: reduce succession
P [311] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [312] send sound_type.itm via sound_type
Q [313] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC4a.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4a.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for EC4a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4a
By: reduce succession
P [313] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [314] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [316] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC4a.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4a.4

Boss_Thread.i: <<Q3>> S4 <<Q>> in sequential composition for EC4a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4a
By: reduce succession
P [316] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [317] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC4a.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4b.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC4b

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4b
By: reduce succession
P [322] << (post_done@now and (exists v~Item that
                                 v in I[[post_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [327] accept AadlEvent via post_done
Q [328] << post_done@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC4b.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4b.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC4b

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4b
By: reduce succession
P [328] << post_done@now >>
S [329] assign display_message.itm.value := iPCA_Types::Message::If_Beep_Press_Stop_Button
Q [330] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC4b.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4b.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for EC4b

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4b
By: reduce succession
P [330] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
S [331] send display_message.itm via display_message
Q [332] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC4b.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4b.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for EC4b

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4b
By: reduce succession
P [332] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
S [333] assign sound_type.itm.value := iPCA_Types::PcaSound::Beep
Q [334] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC4b.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4b.5

Boss_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for EC4b

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4b
By: reduce succession
P [334] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [335] send sound_type.itm via sound_type
Q [336] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC4b.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4b.6

Boss_Thread.i: <<Q5>> S6 <<Q6>> in sequential composition for EC4b

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4b
By: reduce succession
P [336] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [337] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::POST_Passed)
Q [339] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Passed >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC4b.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4b.7

Boss_Thread.i: <<Q6>> S7 <<Q>> in sequential composition for EC4b

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4b
By: reduce succession
P [339] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Passed >>
S [340] send log_event.itm via log_event
Q [207] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC4b.7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_2.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_2
By: reduce succession
P [345] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [350] accept AadlEvent via stop_button_pressed
Q [351] << stop_button_pressed@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_2.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_2
By: reduce succession
P [351] << stop_button_pressed@now >>
S [352] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Audio_Confirmed)
Q [354] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Confirmed >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_2.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for UC1_2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_2
By: reduce succession
P [354] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Confirmed >>
S [355] send log_event.itm via log_event
Q [209] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_2.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC17.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC17

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC17
By: reduce succession
P [360] << TimedOut({post_done},10.0,now)
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [365] assign display_message.itm.value := iPCA_Types::Message::Sound_Failure
Q [366] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC17.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC17.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC17

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC17
By: reduce succession
P [366] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
S [367] send display_message.itm via display_message
Q [368] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC17.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC17.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for EC17

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC17
By: reduce succession
P [368] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
S [369] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [370] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC17.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC17.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for EC17

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC17
By: reduce succession
P [370] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [371] send sound_type.itm via sound_type
Q [372] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC17.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC17.5

Boss_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for EC17

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC17
By: reduce succession
P [372] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [373] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Audio_Not_Confirmed)
Q [375] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Not_Confirmed >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC17.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC17.6

Boss_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for EC17

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC17
By: reduce succession
P [375] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Not_Confirmed >>
S [376] send log_event.itm via log_event
Q [208] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC17.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC17a_stop_button_pressed.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC17a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC17a_stop_button_pressed
By: reduce succession
P [381] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [386] accept AadlEvent via stop_button_pressed
Q [387] << stop_button_pressed@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC17a_stop_button_pressed.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC17a_stop_button_pressed.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC17a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC17a_stop_button_pressed
By: reduce succession
P [387] << stop_button_pressed@now >>
S [388] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [390] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC17a_stop_button_pressed.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC17a_stop_button_pressed.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC17a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC17a_stop_button_pressed
By: reduce succession
P [390] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [391] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC17a_stop_button_pressed.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC17a_timeout.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC17a_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC17a_timeout
By: reduce succession
P [396] << TimedOut({post_done},15.0,now)
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [401] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [403] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC17a_timeout.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC17a_timeout.2

Boss_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for EC17a_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC17a_timeout
By: reduce succession
P [403] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [404] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC17a_timeout.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_3.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_3
By: reduce succession
P [409] << true >>
S [413] assign display_message.itm.value := iPCA_Types::Message::Scan_Badge
Q [414] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_3.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_3.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_3
By: reduce succession
P [414] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [415] send display_message.itm via display_message
Q [416] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_3.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_3.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for UC1_3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_3
By: reduce succession
P [416] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [417] send new AadlEvent() via do_scan
Q [210] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_3.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_3a.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_3a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_3a
By: reduce succession
P [422] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_3_do_scan) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({do_scan},60.0,u))) >>
S [427] accept AadlEvent via scan_done
Q [428] << scan_done@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_3a.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_3a.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_3a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_3a
By: reduce succession
P [428] << scan_done@now >>
S [429] send new AadlEvent() via authenticate_clinician
Q [430] << scan_done@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_3a.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_3a.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC1_3a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_3a
By: reduce succession
P [430] << scan_done@now >>
S [431] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Badge_Scanned)
Q [433] << I[[log_event::itm::value::what,now]] = LoggedEvent::Badge_Scanned >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_3a.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_3a.4

Boss_Thread.i: <<Q3>> S4 <<Q>> in sequential composition for UC1_3a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_3a
By: reduce succession
P [433] << I[[log_event::itm::value::what,now]] = LoggedEvent::Badge_Scanned >>
S [434] send log_event.itm via log_event
Q [211] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_3a.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_3_rescan.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_3_rescan

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_3_rescan
By: reduce succession
P [439] << TimedOut({do_scan},60.0,now)
           and (forall u~Instant in birth(UC1_3_do_scan) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({do_scan},60.0,u))) >>
S [444] assign display_message.itm.value := iPCA_Types::Message::Scan_Badge_Or_Check_Scanner
Q [445] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_3_rescan.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_3_rescan.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_3_rescan

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_3_rescan
By: reduce succession
P [445] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
S [447] send display_message.itm via display_message
Q [448] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_3_rescan.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_3_rescan.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for UC1_3_rescan

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_3_rescan
By: reduce succession
P [448] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
S [450] send new AadlEvent() via do_scan
Q [210] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_3_rescan.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_4.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_4
By: reduce succession
P [455] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [460] accept AadlEvent via authentication_pass
Q [461] << authentication_pass@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_4.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_4.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_4
By: reduce succession
P [461] << authentication_pass@now >>
S [462] assign display_message.itm.value := iPCA_Types::Message::Scan_Wristband
Q [463] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_4.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_4.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC1_4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_4
By: reduce succession
P [463] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [464] send display_message.itm via display_message
Q [465] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_4.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_4.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for UC1_4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_4
By: reduce succession
P [465] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [466] send new AadlEvent() via do_scan
Q [467] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_4.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_4.5

Boss_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for UC1_4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_4
By: reduce succession
P [467] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [468] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Authenticated)
Q [470] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Authenticated >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_4.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_4.6

Boss_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for UC1_4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_4
By: reduce succession
P [470] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Authenticated >>
S [471] send log_event.itm via log_event
Q [213] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_4.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC14.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC14

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC14
By: reduce succession
P [476] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [481] accept AadlEvent via authentication_fail
Q [482] << authentication_fail@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC14.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC14.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC14

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC14
By: reduce succession
P [482] << authentication_fail@now >>
S [483] assign display_message.itm.value := iPCA_Types::Message::Clinician_Not_Authenticated
Q [484] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC14.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC14.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for EC14

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC14
By: reduce succession
P [484] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
S [485] send display_message.itm via display_message
Q [486] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC14.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC14.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for EC14

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC14
By: reduce succession
P [486] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
S [487] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Not_Authenticated)
Q [489] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Not_Authenticated >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC14.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC14.5

Boss_Thread.i: <<Q4>> S5 <<Q>> in sequential composition for EC14

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC14
By: reduce succession
P [489] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Not_Authenticated >>
S [490] send log_event.itm via log_event
Q [212] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC14.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC14a_stop_button_pressed.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC14a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC14a_stop_button_pressed
By: reduce succession
P [495] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [500] accept AadlEvent via stop_button_pressed
Q [501] << stop_button_pressed@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC14a_stop_button_pressed.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC14a_stop_button_pressed.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC14a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC14a_stop_button_pressed
By: reduce succession
P [501] << stop_button_pressed@now >>
S [502] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [504] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC14a_stop_button_pressed.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC14a_stop_button_pressed.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC14a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC14a_stop_button_pressed
By: reduce succession
P [504] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [505] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC14a_stop_button_pressed.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC14a_timeout.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC14a_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC14a_timeout
By: reduce succession
P [510] << TimedOut({authenticate_clinician},90.0,now)
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [515] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [517] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC14a_timeout.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC14a_timeout.2

Boss_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for EC14a_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC14a_timeout
By: reduce succession
P [517] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [518] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC14a_timeout.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_5.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_5

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_5
By: reduce succession
P [523] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({display_message},180.0,u))) >>
S [528] accept AadlEvent via scan_done
Q [529] << scan_done@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_5.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_5.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_5

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_5
By: reduce succession
P [529] << scan_done@now >>
S [530] send new AadlEvent() via authenticate_patient
Q [531] << scan_done@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_5.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_5.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC1_5

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_5
By: reduce succession
P [531] << scan_done@now >>
S [532] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Wristband_Scanned)
Q [534] << I[[log_event::itm::value::what,now]] = LoggedEvent::Wristband_Scanned >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_5.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_5.4

Boss_Thread.i: <<Q3>> S4 <<Q>> in sequential composition for UC1_5

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_5
By: reduce succession
P [534] << I[[log_event::itm::value::what,now]] = LoggedEvent::Wristband_Scanned >>
S [535] send log_event.itm via log_event
Q [214] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_5.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_6.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_6

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_6
By: reduce succession
P [540] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [545] accept AadlEvent via authentication_pass
Q [546] << authentication_pass@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_6.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_6.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_6

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_6
By: reduce succession
P [546] << authentication_pass@now >>
S [547] assign display_message.itm.value := iPCA_Types::Message::Scan_Rx
Q [548] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_6.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_6.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC1_6

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_6
By: reduce succession
P [548] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [549] send display_message.itm via display_message
Q [550] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_6.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_6.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for UC1_6

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_6
By: reduce succession
P [550] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [551] send new AadlEvent() via do_scan
Q [552] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_6.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_6.5

Boss_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for UC1_6

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_6
By: reduce succession
P [552] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [553] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Patient_Authenticated)
Q [555] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Authenticated >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_6.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_6.6

Boss_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for UC1_6

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_6
By: reduce succession
P [555] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Authenticated >>
S [556] send log_event.itm via log_event
Q [216] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_6.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC15.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC15

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC15
By: reduce succession
P [561] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [566] accept AadlEvent via authentication_fail
Q [567] << authentication_fail@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC15.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC15.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC15

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC15
By: reduce succession
P [567] << authentication_fail@now >>
S [568] assign display_message.itm.value := iPCA_Types::Message::Patient_Not_Authenticated
Q [569] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC15.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC15.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for EC15

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC15
By: reduce succession
P [569] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
S [570] send display_message.itm via display_message
Q [571] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC15.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC15.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for EC15

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC15
By: reduce succession
P [571] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
S [572] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Patient_Not_Authenticated)
Q [574] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Not_Authenticated >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC15.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC15.5

Boss_Thread.i: <<Q4>> S5 <<Q>> in sequential composition for EC15

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC15
By: reduce succession
P [574] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Not_Authenticated >>
S [575] send log_event.itm via log_event
Q [215] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC15.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC15a_stop_button_pressed.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC15a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC15a_stop_button_pressed
By: reduce succession
P [580] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [585] accept AadlEvent via stop_button_pressed
Q [586] << stop_button_pressed@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC15a_stop_button_pressed.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC15a_stop_button_pressed.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC15a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC15a_stop_button_pressed
By: reduce succession
P [586] << stop_button_pressed@now >>
S [587] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [589] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC15a_stop_button_pressed.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC15a_stop_button_pressed.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC15a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC15a_stop_button_pressed
By: reduce succession
P [589] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [590] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC15a_stop_button_pressed.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC15a_timeout.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC15a_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC15a_timeout
By: reduce succession
P [595] << TimedOut({authenticate_patient},90.0,now)
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [600] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [602] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC15a_timeout.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC15a_timeout.2

Boss_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for EC15a_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC15a_timeout
By: reduce succession
P [602] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [603] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC15a_timeout.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_7.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_7

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_7
By: reduce succession
P [608] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({display_message},180.0,u))) >>
S [613] accept AadlEvent via scan_done
Q [614] << scan_done@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_7.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_7.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_7

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_7
By: reduce succession
P [614] << scan_done@now >>
S [615] send new AadlEvent() via authenticate_prescription
Q [616] << scan_done@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_7.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_7.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC1_7

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_7
By: reduce succession
P [616] << scan_done@now >>
S [617] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Scanned)
Q [619] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Scanned >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_7.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_7.4

Boss_Thread.i: <<Q3>> S4 <<Q>> in sequential composition for UC1_7

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_7
By: reduce succession
P [619] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Scanned >>
S [620] send log_event.itm via log_event
Q [217] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_7.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_8.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_8

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_8
By: reduce succession
P [625] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [630] accept AadlEvent via authentication_pass
Q [631] << authentication_pass@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_8.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_8.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_8

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_8
By: reduce succession
P [631] << authentication_pass@now >>
S [632] send new AadlEvent() via check_prescription
Q [633] << authentication_pass@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_8.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_8.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC1_8

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_8
By: reduce succession
P [633] << authentication_pass@now >>
S [634] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Authenticated)
Q [636] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Authenticated >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_8.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_8.4

Boss_Thread.i: <<Q3>> S4 <<Q>> in sequential composition for UC1_8

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_8
By: reduce succession
P [636] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Authenticated >>
S [637] send log_event.itm via log_event
Q [219] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_8.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC16.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC16

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC16
By: reduce succession
P [642] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [647] accept AadlEvent via authentication_fail
Q [648] << authentication_fail@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC16.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC16.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC16

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC16
By: reduce succession
P [648] << authentication_fail@now >>
S [649] assign display_message.itm.value := iPCA_Types::Message::Prescription_Not_Authenticated
Q [650] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC16.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC16.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for EC16

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC16
By: reduce succession
P [650] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
S [651] send display_message.itm via display_message
Q [652] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC16.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC16.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for EC16

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC16
By: reduce succession
P [652] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
S [653] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Not_Authenticated)
Q [655] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Not_Authenticated >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC16.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC16.5

Boss_Thread.i: <<Q4>> S5 <<Q>> in sequential composition for EC16

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC16
By: reduce succession
P [655] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Not_Authenticated >>
S [656] send log_event.itm via log_event
Q [218] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC16.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC16a_stop_button_pressed.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC16a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC16a_stop_button_pressed
By: reduce succession
P [661] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [666] accept AadlEvent via stop_button_pressed
Q [667] << stop_button_pressed@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC16a_stop_button_pressed.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC16a_stop_button_pressed.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC16a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC16a_stop_button_pressed
By: reduce succession
P [667] << stop_button_pressed@now >>
S [668] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [670] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC16a_stop_button_pressed.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC16a_stop_button_pressed.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC16a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC16a_stop_button_pressed
By: reduce succession
P [670] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [671] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC16a_stop_button_pressed.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC16a_timeout.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC16a_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC16a_timeout
By: reduce succession
P [676] << TimedOut({authenticate_prescription},90.0,now)
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [681] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [683] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC16a_timeout.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC16a_timeout.2

Boss_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for EC16a_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC16a_timeout
By: reduce succession
P [683] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [684] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC16a_timeout.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9a.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_9a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_9a
By: reduce succession
P [689] << (drug_not_in_library@now and (exists v~Item that
                                           v in
                                            I[[drug_not_in_library::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_check) ., now are
                  not ((drug_not_in_library@u and (exists v~Item that
                        v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
                            or (hard_limit_violated@u and (exists v~Item that
                                  v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
                                      or (reject_soft_limit_exception@u and (exists v~Item that
                                            v in
                                      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
                                                or (prescription_okay@u and (exists v~Item that
                                                      v in
                                                I[[prescription_okay::incomingBuffer::elements,u]]))
                                                          or
                                                          TimedOut({check_prescription},180.0,u)))
                                                          >>
S [694] accept AadlEvent via drug_not_in_library
Q [695] << drug_not_in_library@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_9a.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9a.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_9a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_9a
By: reduce succession
P [695] << drug_not_in_library@now >>
S [696] assign display_message.itm.value := iPCA_Types::Message::drug_not_in_library
Q [697] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_9a.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9a.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC1_9a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_9a
By: reduce succession
P [697] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
S [698] send display_message.itm via display_message
Q [699] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_9a.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9a.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for UC1_9a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_9a
By: reduce succession
P [699] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
S [700] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Drug_Not_In_Library)
Q [702] << I[[log_event::itm::value::what,now]] = LoggedEvent::Drug_Not_In_Library >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_9a.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9a.5

Boss_Thread.i: <<Q4>> S5 <<Q>> in sequential composition for UC1_9a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_9a
By: reduce succession
P [702] << I[[log_event::itm::value::what,now]] = LoggedEvent::Drug_Not_In_Library >>
S [703] send log_event.itm via log_event
Q [220] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_9a.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9b_stop_button_pressed.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_9b_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_9b_stop_button_pressed
By: reduce succession
P [708] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [713] accept AadlEvent via stop_button_pressed
Q [714] << stop_button_pressed@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_9b_stop_button_pressed.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9b_stop_button_pressed.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_9b_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_9b_stop_button_pressed
By: reduce succession
P [714] << stop_button_pressed@now >>
S [715] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [717] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_9b_stop_button_pressed.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9b_stop_button_pressed.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for UC1_9b_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_9b_stop_button_pressed
By: reduce succession
P [717] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [718] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_9b_stop_button_pressed.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9b_timeout.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_9b_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_9b_timeout
By: reduce succession
P [723] << TimedOut({check_prescription},90.0,now)
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [728] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [730] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_9b_timeout.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9b_timeout.2

Boss_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for UC1_9b_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_9b_timeout
By: reduce succession
P [730] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [731] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_9b_timeout.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC3.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC3
By: reduce succession
P [736] << (hard_limit_violated@now and (exists v~Item that
                                           v in
                                            I[[hard_limit_violated::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_check) ., now are
                  not ((drug_not_in_library@u and (exists v~Item that
                        v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
                            or (hard_limit_violated@u and (exists v~Item that
                                  v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
                                      or (reject_soft_limit_exception@u and (exists v~Item that
                                            v in
                                      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
                                                or (prescription_okay@u and (exists v~Item that
                                                      v in
                                                I[[prescription_okay::incomingBuffer::elements,u]]))
                                                          or
                                                          TimedOut({check_prescription},180.0,u)))
                                                          >>
S [741] accept AadlEvent via hard_limit_violated
Q [742] << hard_limit_violated@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC3.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC3.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC3
By: reduce succession
P [742] << hard_limit_violated@now >>
S [743] assign display_message.itm.value := iPCA_Types::Message::hard_limit_violated
Q [744] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC3.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC3.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for EC3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC3
By: reduce succession
P [744] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
S [745] send display_message.itm via display_message
Q [746] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC3.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC3.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for EC3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC3
By: reduce succession
P [746] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
S [747] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Hard_Limit_Violated)
Q [749] << I[[log_event::itm::value::what,now]] = LoggedEvent::Hard_Limit_Violated >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC3.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC3.5

Boss_Thread.i: <<Q4>> S5 <<Q>> in sequential composition for EC3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC3
By: reduce succession
P [749] << I[[log_event::itm::value::what,now]] = LoggedEvent::Hard_Limit_Violated >>
S [750] send log_event.itm via log_event
Q [221] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC3.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC3a_stop_button_pressed.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC3a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC3a_stop_button_pressed
By: reduce succession
P [755] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [760] accept AadlEvent via stop_button_pressed
Q [761] << stop_button_pressed@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC3a_stop_button_pressed.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC3a_stop_button_pressed.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC3a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC3a_stop_button_pressed
By: reduce succession
P [761] << stop_button_pressed@now >>
S [762] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [764] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC3a_stop_button_pressed.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC3a_stop_button_pressed.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC3a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC3a_stop_button_pressed
By: reduce succession
P [764] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [765] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC3a_stop_button_pressed.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC3a_timeout.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC3a_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC3a_timeout
By: reduce succession
P [770] << TimedOut({hard_limit_violated},90.0,now)
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [775] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [777] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC3a_timeout.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC3a_timeout.2

Boss_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for EC3a_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC3a_timeout
By: reduce succession
P [777] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [778] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC3a_timeout.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC2.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC2
By: reduce succession
P [783] << (reject_soft_limit_exception@now and (exists v~Item that
                 v in I[[reject_soft_limit_exception::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_check) ., now are
                  not ((drug_not_in_library@u and (exists v~Item that
                        v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
                            or (hard_limit_violated@u and (exists v~Item that
                                  v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
                                      or (reject_soft_limit_exception@u and (exists v~Item that
                                            v in
                                      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
                                                or (prescription_okay@u and (exists v~Item that
                                                      v in
                                                I[[prescription_okay::incomingBuffer::elements,u]]))
                                                          or
                                                          TimedOut({check_prescription},180.0,u)))
                                                          >>
S [788] accept AadlEvent via reject_soft_limit_exception
Q [789] << reject_soft_limit_exception@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC2.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC2
By: reduce succession
P [789] << reject_soft_limit_exception@now >>
S [790] assign display_message.itm.value := iPCA_Types::Message::Soft_Limit_Rejected
Q [791] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC2.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for EC2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC2
By: reduce succession
P [791] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
S [792] send display_message.itm via display_message
Q [793] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC2.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC2.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for EC2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC2
By: reduce succession
P [793] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
S [794] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Soft_Limit_Rejected)
Q [796] << I[[log_event::itm::value::what,now]] = LoggedEvent::Soft_Limit_Rejected >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC2.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC2.5

Boss_Thread.i: <<Q4>> S5 <<Q>> in sequential composition for EC2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC2
By: reduce succession
P [796] << I[[log_event::itm::value::what,now]] = LoggedEvent::Soft_Limit_Rejected >>
S [797] send log_event.itm via log_event
Q [222] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC2.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC2a_stop_button_pressed.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC2a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC2a_stop_button_pressed
By: reduce succession
P [802] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [807] accept AadlEvent via stop_button_pressed
Q [808] << stop_button_pressed@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC2a_stop_button_pressed.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC2a_stop_button_pressed.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC2a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC2a_stop_button_pressed
By: reduce succession
P [808] << stop_button_pressed@now >>
S [809] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [811] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC2a_stop_button_pressed.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC2a_stop_button_pressed.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC2a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC2a_stop_button_pressed
By: reduce succession
P [811] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [812] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC2a_stop_button_pressed.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC2a_timeout.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC2a_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC2a_timeout
By: reduce succession
P [817] << TimedOut({reject_soft_limit_exception},90.0,now)
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [822] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [824] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC2a_timeout.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC2a_timeout.2

Boss_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for EC2a_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC2a_timeout
By: reduce succession
P [824] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [825] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC2a_timeout.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9c.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_9c

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_9c
By: reduce succession
P [830] << (prescription_okay@now and (exists v~Item that
                                         v in I[[prescription_okay::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_check) ., now are
                  not ((drug_not_in_library@u and (exists v~Item that
                        v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
                            or (hard_limit_violated@u and (exists v~Item that
                                  v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
                                      or (reject_soft_limit_exception@u and (exists v~Item that
                                            v in
                                      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
                                                or (prescription_okay@u and (exists v~Item that
                                                      v in
                                                I[[prescription_okay::incomingBuffer::elements,u]]))
                                                          or
                                                          TimedOut({check_prescription},180.0,u)))
                                                          >>
S [835] accept AadlEvent via prescription_okay
Q [836] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_9c.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9c.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_9c

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_9c
By: reduce succession
P [836] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [838] assign display_message.itm.value := iPCA_Types::Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
Q [839] << I[[display_message::itm::value,now]] =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_9c.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9c.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC1_9c

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_9c
By: reduce succession
P [839] << I[[display_message::itm::value,now]] =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [842] send display_message.itm via display_message
Q [843] << I[[display_message::itm::value,now]] =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_9c.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9c.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for UC1_9c

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_9c
By: reduce succession
P [843] << I[[display_message::itm::value,now]] =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [846] send new AadlEvent() via begin_infusion
Q [847] << I[[display_message::itm::value,now]] =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_9c.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9c.5

Boss_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for UC1_9c

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_9c
By: reduce succession
P [847] << I[[display_message::itm::value,now]] =
               Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [850] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Approved)
Q [852] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_9c.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_9c.6

Boss_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for UC1_9c

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_9c
By: reduce succession
P [852] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [854] send log_event.itm via log_event
Q [224] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_9c.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_10.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_10

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_10
By: reduce succession
P [224] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (door_closed@now and (exists v~Item that
                                       v in I[[door_closed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are
                  not ((door_closed@u and (exists v~Item that
                                             v in I[[door_closed::incomingBuffer::elements,u]]))
                                                 or TimedOut({display_message},180.0,u))) >>
S [864] accept AadlEvent via door_closed
Q [865] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_10.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_10.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_10

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_10
By: reduce succession
P [865] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [867] assign display_message.itm.value := iPCA_Types::Message::Attach_Tube
Q [868] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_10.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_10.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC1_10

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_10
By: reduce succession
P [868] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [870] send display_message.itm via display_message
Q [871] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_10.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_10.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for UC1_10

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_10
By: reduce succession
P [871] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [873] assign vial_loaded.itm.value := true
Q [874] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_10.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_10.5

Boss_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for UC1_10

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_10
By: reduce succession
P [874] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [876] send vial_loaded.itm via vial_loaded
Q [877] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_10.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_10.6

Boss_Thread.i: <<Q5>> S6 <<Q6>> in sequential composition for UC1_10

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_10
By: reduce succession
P [877] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [879] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Door_Closed)
Q [881] << I[[log_event::itm::value::what,now]] = LoggedEvent::Door_Closed
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_10.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_10.7

Boss_Thread.i: <<Q6>> S7 <<Q>> in sequential composition for UC1_10

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_10
By: reduce succession
P [881] << I[[log_event::itm::value::what,now]] = LoggedEvent::Door_Closed
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [883] send log_event.itm via log_event
Q [226] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_10.7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_11.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_11

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_11
By: reduce succession
P [226] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({door_closed},20.0,now)
           and (forall u~Instant in birth(UC1_11_display_attach_tube) ., now are
                  not TimedOut({door_closed},20.0,u)) >>
S [893] assign display_message.itm.value := iPCA_Types::Message::Press_start_to_begin_priming
Q [894] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_11.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_11.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_11

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_11
By: reduce succession
P [894] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [896] send display_message.itm via display_message
Q [897] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_11.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_11.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC1_11

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_11
By: reduce succession
P [897] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [899] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Ready_To_Prime)
Q [901] << I[[log_event::itm::value::what,now]] = LoggedEvent::Ready_To_Prime
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_11.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_11.4

Boss_Thread.i: <<Q3>> S4 <<Q>> in sequential composition for UC1_11

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_11
By: reduce succession
P [901] << I[[log_event::itm::value::what,now]] = LoggedEvent::Ready_To_Prime
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [903] send log_event.itm via log_event
Q [228] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_11.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_12.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_12

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_12
By: reduce succession
P [228] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [913] accept AadlEvent via start_button_pressed
Q [914] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_12.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_12.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_12

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_12
By: reduce succession
P [914] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [916] assign display_message.itm.value := iPCA_Types::Message::Press_stop_to_end_priming
Q [917] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_12.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_12.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC1_12

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_12
By: reduce succession
P [917] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [919] send display_message.itm via display_message
Q [920] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_12.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_12.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for UC1_12

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_12
By: reduce succession
P [920] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [922] send new AadlEvent() via begin_priming
Q [923] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_12.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_12.5

Boss_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for UC1_12

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_12
By: reduce succession
P [923] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [925] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Started)
Q [927] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Started
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_12.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_12.6

Boss_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for UC1_12

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_12
By: reduce succession
P [927] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Started
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [929] send log_event.itm via log_event
Q [230] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_12.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_13.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_13

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_13
By: reduce succession
P [230] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [939] accept AadlEvent via stop_button_pressed
Q [940] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_13.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_13.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_13

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_13
By: reduce succession
P [940] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [942] assign display_message.itm.value := iPCA_Types::Message::Insert_Needle_Then_Press_Start
Q [943] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_13.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_13.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC1_13

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_13
By: reduce succession
P [943] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [945] send display_message.itm via display_message
Q [946] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_13.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_13.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for UC1_13

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_13
By: reduce succession
P [946] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [948] send new AadlEvent() via end_priming
Q [949] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_13.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_13.5

Boss_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for UC1_13

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_13
By: reduce succession
P [949] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [951] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Stopped)
Q [953] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Stopped
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_13.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_13.6

Boss_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for UC1_13

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_13
By: reduce succession
P [953] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Stopped
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [955] send log_event.itm via log_event
Q [233] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_13.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC6.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC6

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC6
By: reduce succession
P [230] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({begin_priming},6.0,now)
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [965] assign display_message.itm.value := iPCA_Types::Message::Priming_Failure
Q [966] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC6.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC6.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC6

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC6
By: reduce succession
P [966] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [967] send display_message.itm via display_message
Q [968] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC6.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC6.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for EC6

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC6
By: reduce succession
P [968] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [969] send new AadlEvent() via end_priming
Q [970] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC6.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC6.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for EC6

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC6
By: reduce succession
P [970] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [971] send new AadlEvent() via priming_failure
Q [972] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC6.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC6.5

Boss_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for EC6

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC6
By: reduce succession
P [972] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [973] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Failed)
Q [975] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Failed >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC6.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC6.6

Boss_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for EC6

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC6
By: reduce succession
P [975] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Failed >>
S [976] send log_event.itm via log_event
Q [231] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC6.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC6a_stop_button_pressed.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC6a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC6a_stop_button_pressed
By: reduce succession
P [981] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},90.0,u))) >>
S [986] accept AadlEvent via stop_button_pressed
Q [987] << stop_button_pressed@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC6a_stop_button_pressed.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC6a_stop_button_pressed.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC6a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC6a_stop_button_pressed
By: reduce succession
P [987] << stop_button_pressed@now >>
S [988] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [990] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC6a_stop_button_pressed.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC6a_stop_button_pressed.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC6a_stop_button_pressed

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC6a_stop_button_pressed
By: reduce succession
P [990] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [991] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC6a_stop_button_pressed.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC6a_timeout.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC6a_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC6a_timeout
By: reduce succession
P [996] << TimedOut({begin_priming},90.0,now)
           and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},90.0,u))) >>
S [1001] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [1003] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC6a_timeout.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC6a_timeout.2

Boss_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for EC6a_timeout

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC6a_timeout
By: reduce succession
P [1003] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [1004] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC6a_timeout.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_15.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_15

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_15
By: reduce succession
P [233] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [1014] accept AadlEvent via start_button_pressed
Q [1015] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_15.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_15.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_15

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_15
By: reduce succession
P [1015] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1017] send new AadlEvent() via begin_infusion
Q [1018] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_15.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_15.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC1_15

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_15
By: reduce succession
P [1018] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1020] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Started)
Q [1022] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_15.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_15.4

Boss_Thread.i: <<Q3>> S4 <<Q>> in sequential composition for UC1_15

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_15
By: reduce succession
P [1022] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1024] send log_event.itm via log_event
Q [244] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_15.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_wristband_pause.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC24_wristband_pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_wristband_pause
By: reduce succession
P [1029] << TimedOut({display_message},180.0,now)
            and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({display_message},180.0,u))) >>
S [1034] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)
Q [1036] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_wristband_pause.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_wristband_pause.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC24_wristband_pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_wristband_pause
By: reduce succession
P [1036] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1038] send log_event.itm via log_event
Q [1039] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_wristband_pause.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_wristband_pause.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC24_wristband_pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_wristband_pause
By: reduce succession
P [1039] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1041] send new AadlEvent() via long_pause
Q [234] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_wristband_pause.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_wristband_resume.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC24_wristband_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_wristband_resume
By: reduce succession
P [1046] << (authentication_pass@now and (exists v~Item that
                                            v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_wristband) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (scan_done@u and (exists v~Item that
                                   v in I[[scan_done::incomingBuffer::elements,u]]))
                                       or (authentication_fail@u and (exists v~Item that
                                             v in
                                            I[[authentication_fail::incomingBuffer::elements,u]]))))
                                                 >>
S [1051] accept AadlEvent via authentication_pass
Q [1052] << authentication_pass@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_wristband_resume.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_wristband_resume.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC24_wristband_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_wristband_resume
By: reduce succession
P [1052] << authentication_pass@now >>
S [1053] assign display_message.itm.value := iPCA_Types::Message::Scan_Wristband
Q [1054] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_wristband_resume.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_wristband_resume.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for EC24_wristband_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_wristband_resume
By: reduce succession
P [1054] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [1055] send display_message.itm via display_message
Q [1056] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_wristband_resume.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_wristband_resume.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for EC24_wristband_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_wristband_resume
By: reduce succession
P [1056] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [1057] send new AadlEvent() via do_scan
Q [1058] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_wristband_resume.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_wristband_resume.5

Boss_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for EC24_wristband_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_wristband_resume
By: reduce succession
P [1058] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [1059] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)
Q [1061] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_wristband_resume.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_wristband_resume.6

Boss_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for EC24_wristband_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_wristband_resume
By: reduce succession
P [1061] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>
S [1062] send log_event.itm via log_event
Q [213] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_wristband_resume.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_wristband_scan.1

Boss_Thread.i: <<P>> S1 <<Q>> in sequential composition for EC24_wristband_scan

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_wristband_scan
By: reduce succession
P [1067] << (scan_done@now and (exists v~Item that
                                  v in I[[scan_done::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_wristband) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (scan_done@u and (exists v~Item that
                                   v in I[[scan_done::incomingBuffer::elements,u]]))
                                       or (authentication_fail@u and (exists v~Item that
                                             v in
                                            I[[authentication_fail::incomingBuffer::elements,u]]))))
                                                 >>
S [1072] accept AadlEvent via scan_done
Q [234] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_wristband_scan.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_wristband_fail.1

Boss_Thread.i: <<P>> S1 <<Q>> in sequential composition for EC24_wristband_fail

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_wristband_fail
By: reduce succession
P [1077] << (authentication_fail@now and (exists v~Item that
                                            v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_wristband) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (scan_done@u and (exists v~Item that
                                   v in I[[scan_done::incomingBuffer::elements,u]]))
                                       or (authentication_fail@u and (exists v~Item that
                                             v in
                                            I[[authentication_fail::incomingBuffer::elements,u]]))))
                                                 >>
S [1082] accept AadlEvent via authentication_fail
Q [234] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_wristband_fail.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_label_pause.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC24_label_pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_label_pause
By: reduce succession
P [1087] << TimedOut({display_message},180.0,now)
            and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({display_message},180.0,u))) >>
S [1092] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)
Q [1094] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_label_pause.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_label_pause.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC24_label_pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_label_pause
By: reduce succession
P [1094] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1096] send log_event.itm via log_event
Q [1097] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_label_pause.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_label_pause.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC24_label_pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_label_pause
By: reduce succession
P [1097] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1099] send new AadlEvent() via long_pause
Q [235] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_label_pause.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_label_resume.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC24_label_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_label_resume
By: reduce succession
P [1104] << (authentication_pass@now and (exists v~Item that
                                            v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_label) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (scan_done@u and (exists v~Item that
                                   v in I[[scan_done::incomingBuffer::elements,u]]))
                                       or (authentication_fail@u and (exists v~Item that
                                             v in
                                            I[[authentication_fail::incomingBuffer::elements,u]]))))
                                                 >>
S [1109] accept AadlEvent via authentication_pass
Q [1110] << authentication_pass@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_label_resume.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_label_resume.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC24_label_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_label_resume
By: reduce succession
P [1110] << authentication_pass@now >>
S [1111] assign display_message.itm.value := iPCA_Types::Message::Scan_Rx
Q [1112] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_label_resume.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_label_resume.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for EC24_label_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_label_resume
By: reduce succession
P [1112] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [1113] send display_message.itm via display_message
Q [1114] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_label_resume.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_label_resume.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for EC24_label_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_label_resume
By: reduce succession
P [1114] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [1115] send new AadlEvent() via do_scan
Q [1116] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_label_resume.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_label_resume.5

Boss_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for EC24_label_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_label_resume
By: reduce succession
P [1116] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [1117] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)
Q [1119] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_label_resume.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_label_resume.6

Boss_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for EC24_label_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_label_resume
By: reduce succession
P [1119] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>
S [1120] send log_event.itm via log_event
Q [216] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_label_resume.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_label_scan.1

Boss_Thread.i: <<P>> S1 <<Q>> in sequential composition for EC24_label_scan

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_label_scan
By: reduce succession
P [1125] << (scan_done@now and (exists v~Item that
                                  v in I[[scan_done::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_label) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (scan_done@u and (exists v~Item that
                                   v in I[[scan_done::incomingBuffer::elements,u]]))
                                       or (authentication_fail@u and (exists v~Item that
                                             v in
                                            I[[authentication_fail::incomingBuffer::elements,u]]))))
                                                 >>
S [1130] accept AadlEvent via scan_done
Q [235] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_label_scan.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_label_fail.1

Boss_Thread.i: <<P>> S1 <<Q>> in sequential composition for EC24_label_fail

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_label_fail
By: reduce succession
P [1135] << (authentication_fail@now and (exists v~Item that
                                            v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_label) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (scan_done@u and (exists v~Item that
                                   v in I[[scan_done::incomingBuffer::elements,u]]))
                                       or (authentication_fail@u and (exists v~Item that
                                             v in
                                            I[[authentication_fail::incomingBuffer::elements,u]]))))
                                                 >>
S [1140] accept AadlEvent via authentication_fail
Q [235] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_label_fail.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_check_pause.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC24_check_pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_check_pause
By: reduce succession
P [1145] << TimedOut({check_prescription},180.0,now)
            and (forall u~Instant in birth(UC1_9_drug_check) ., now are
                   not ((drug_not_in_library@u and (exists v~Item that
                         v in I[[drug_not_in_library::incomingBuffer::elements,u]]))
                             or (hard_limit_violated@u and (exists v~Item that
                                   v in I[[hard_limit_violated::incomingBuffer::elements,u]]))
                                       or (reject_soft_limit_exception@u and (exists v~Item that
                                             v in
                                      I[[reject_soft_limit_exception::incomingBuffer::elements,u]]))
                                                 or (prescription_okay@u and (exists v~Item that
                                                       v in
                                                I[[prescription_okay::incomingBuffer::elements,u]]))
                                                           or
                                                           TimedOut({check_prescription},180.0,u)))
                                                           >>
S [1150] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)
Q [1152] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_check_pause.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_check_pause.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC24_check_pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_check_pause
By: reduce succession
P [1152] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1154] send log_event.itm via log_event
Q [1155] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_check_pause.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_check_pause.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC24_check_pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_check_pause
By: reduce succession
P [1155] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1157] send new AadlEvent() via long_pause
Q [236] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_check_pause.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_check_resume.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC24_check_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_check_resume
By: reduce succession
P [1162] << (authentication_pass@now and (exists v~Item that
                                            v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_check) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (prescription_okay@u and (exists v~Item that
                                   v in I[[prescription_okay::incomingBuffer::elements,u]])))) >>
S [1167] accept AadlEvent via authentication_pass
Q [1168] << authentication_pass@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_check_resume.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_check_resume.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC24_check_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_check_resume
By: reduce succession
P [1168] << authentication_pass@now >>
S [1169] send new AadlEvent() via check_prescription
Q [1170] << authentication_pass@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_check_resume.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_check_resume.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for EC24_check_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_check_resume
By: reduce succession
P [1170] << authentication_pass@now >>
S [1171] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)
Q [1173] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_check_resume.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_check_resume.4

Boss_Thread.i: <<Q3>> S4 <<Q>> in sequential composition for EC24_check_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_check_resume
By: reduce succession
P [1173] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>
S [1174] send log_event.itm via log_event
Q [219] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_check_resume.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_vial_pause.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC24_vial_pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_vial_pause
By: reduce succession
P [224] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are
                  not ((door_closed@u and (exists v~Item that
                                             v in I[[door_closed::incomingBuffer::elements,u]]))
                                                 or TimedOut({display_message},180.0,u))) >>
S [1184] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)
Q [1186] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_vial_pause.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_vial_pause.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC24_vial_pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_vial_pause
By: reduce succession
P [1186] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1189] send log_event.itm via log_event
Q [1190] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_vial_pause.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_vial_pause.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC24_vial_pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_vial_pause
By: reduce succession
P [1190] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1192] send new AadlEvent() via long_pause
Q [238] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_vial_pause.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_vial_resume.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC24_vial_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_vial_resume
By: reduce succession
P [238] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_vial) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (door_closed@u and (exists v~Item that
                                  v in I[[door_closed::incomingBuffer::elements,u]])))) >>
S [1202] accept AadlEvent via authentication_pass
Q [1203] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_vial_resume.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_vial_resume.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC24_vial_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_vial_resume
By: reduce succession
P [1203] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1205] assign display_message.itm.value := iPCA_Types::Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
Q [1206] << I[[display_message::itm::value,now]] =
                Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_vial_resume.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_vial_resume.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for EC24_vial_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_vial_resume
By: reduce succession
P [1206] << I[[display_message::itm::value,now]] =
                Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1209] send display_message.itm via display_message
Q [1210] << I[[display_message::itm::value,now]] =
                Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_vial_resume.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_vial_resume.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for EC24_vial_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_vial_resume
By: reduce succession
P [1210] << I[[display_message::itm::value,now]] =
                Message::Insert_Vial_Close_Door_and_Attach_Infusion_Set
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1213] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)
Q [1215] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_vial_resume.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_vial_resume.5

Boss_Thread.i: <<Q4>> S5 <<Q>> in sequential composition for EC24_vial_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_vial_resume
By: reduce succession
P [1215] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1217] send log_event.itm via log_event
Q [224] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_vial_resume.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_vial_door.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC24_vial_door

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_vial_door
By: reduce succession
P [238] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (door_closed@now and (exists v~Item that
                                       v in I[[door_closed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_vial) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (door_closed@u and (exists v~Item that
                                  v in I[[door_closed::incomingBuffer::elements,u]])))) >>
S [1227] accept AadlEvent via door_closed
Q [1228] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_vial_door.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Boss_Thread.i: <<Q1>> -> <<Q>> in sequential composition for EC24_vial_door

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_vial_door
By: reduce succession
P [1228] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1230] ->
Q [238] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_vial_door.2» :
    holds (cond% << EC24_vial_door_2 : display_message,check_prescription,prescription_okay,door_closed,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-! ### Boss_Thread.i::EC24_prime_pause.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC24_prime_pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_prime_pause
By: reduce succession
P [228] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [1239] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)
Q [1241] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_prime_pause.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_prime_pause.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC24_prime_pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_prime_pause
By: reduce succession
P [1241] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1244] send log_event.itm via log_event
Q [1245] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_prime_pause.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_prime_pause.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC24_prime_pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_prime_pause
By: reduce succession
P [1245] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1247] send new AadlEvent() via long_pause
Q [240] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_prime_pause.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_prime_resume.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC24_prime_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_prime_resume
By: reduce succession
P [240] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_prime) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1257] accept AadlEvent via authentication_pass
Q [1258] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_prime_resume.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_prime_resume.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC24_prime_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_prime_resume
By: reduce succession
P [1258] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1260] assign display_message.itm.value := iPCA_Types::Message::Press_start_to_begin_priming
Q [1261] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_prime_resume.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_prime_resume.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for EC24_prime_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_prime_resume
By: reduce succession
P [1261] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1263] send display_message.itm via display_message
Q [1264] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_prime_resume.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_prime_resume.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for EC24_prime_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_prime_resume
By: reduce succession
P [1264] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1266] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)
Q [1268] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_prime_resume.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_prime_resume.5

Boss_Thread.i: <<Q4>> S5 <<Q>> in sequential composition for EC24_prime_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_prime_resume
By: reduce succession
P [1268] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1270] send log_event.itm via log_event
Q [228] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_prime_resume.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_prime_start.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC24_prime_start

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_prime_start
By: reduce succession
P [240] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_prime) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1280] accept AadlEvent via start_button_pressed
Q [1281] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_prime_start.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Boss_Thread.i: <<Q1>> -> <<Q>> in sequential composition for EC24_prime_start

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_prime_start
By: reduce succession
P [1281] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1283] ->
Q [240] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_prime_start.2» :
    holds (cond% << EC24_prime_start_2 : display_message,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-! ### Boss_Thread.i::EC24_needle_pause.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC24_needle_pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_needle_pause
By: reduce succession
P [233] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [1292] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)
Q [1294] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_needle_pause.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_needle_pause.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC24_needle_pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_needle_pause
By: reduce succession
P [1294] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1297] send log_event.itm via log_event
Q [1298] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_needle_pause.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_needle_pause.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC24_needle_pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_needle_pause
By: reduce succession
P [1298] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1300] send new AadlEvent() via long_pause
Q [242] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_needle_pause.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_needle_resume.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC24_needle_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_needle_resume
By: reduce succession
P [242] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_needle) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1310] accept AadlEvent via authentication_pass
Q [1311] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_needle_resume.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_needle_resume.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC24_needle_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_needle_resume
By: reduce succession
P [1311] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1313] assign display_message.itm.value := iPCA_Types::Message::Insert_Needle_Then_Press_Start
Q [1314] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_needle_resume.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_needle_resume.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for EC24_needle_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_needle_resume
By: reduce succession
P [1314] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1316] send display_message.itm via display_message
Q [1317] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_needle_resume.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_needle_resume.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for EC24_needle_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_needle_resume
By: reduce succession
P [1317] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1319] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)
Q [1321] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_needle_resume.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_needle_resume.5

Boss_Thread.i: <<Q4>> S5 <<Q>> in sequential composition for EC24_needle_resume

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_needle_resume
By: reduce succession
P [1321] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1323] send log_event.itm via log_event
Q [233] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_needle_resume.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_needle_start.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC24_needle_start

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_needle_start
By: reduce succession
P [242] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_needle) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1333] accept AadlEvent via start_button_pressed
Q [1334] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_needle_start.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Boss_Thread.i: <<Q1>> -> <<Q>> in sequential composition for EC24_needle_start

`P implies Q` at every instant `now`.

```
From: Boss_Thread.i::EC24_needle_start
By: reduce succession
P [1334] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1336] ->
Q [242] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
``` -/
theorem «EC24_needle_start.2» :
    holds (cond% << EC24_needle_start_2 : display_message,start_button_pressed,check_prescription,prescription_okay,low_reservoir,empty_reservoir~Occurrence :
    ((I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] = I[[log_event::itm::value,now]])
      and ((TimedOut({display_message},180.0,now) or TimedOut({check_prescription},180.0,now))
      implies I[[iPCA_Assertions::LONG_PAUSE,now]] = true) and (prescription_okay@now
      implies (I[[iPCA_Assertions::RxOKAY,now]] = true)) and (low_reservoir@now
      implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (empty_reservoir@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)))
    implies
    ((start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true)
    implies
    (I[[iPCA_Assertions::RxOKAY,now]] = true)) >>) := by
  po_tauto

/-! ### Boss_Thread.i::EC24_check_okay.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC24_check_okay

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_check_okay
By: reduce succession
P [1340] << (prescription_okay@now and (exists v~Item that
                                          v in
                                              I[[prescription_okay::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_check) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (prescription_okay@u and (exists v~Item that
                                   v in I[[prescription_okay::incomingBuffer::elements,u]])))) >>
S [1345] accept AadlEvent via prescription_okay
Q [1346] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_check_okay.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_check_okay.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC24_check_okay

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_check_okay
By: reduce succession
P [1346] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1348] send new AadlEvent() via begin_infusion
Q [1349] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_check_okay.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_check_okay.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for EC24_check_okay

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_check_okay
By: reduce succession
P [1349] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1351] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Approved)
Q [1353] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_check_okay.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC24_check_okay.4

Boss_Thread.i: <<Q3>> S4 <<Q>> in sequential composition for EC24_check_okay

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC24_check_okay
By: reduce succession
P [1353] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1355] send log_event.itm via log_event
Q [238] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC24_check_okay.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_16.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_16

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_16
By: reduce succession
P [244] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_15_continue_basal) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                      or (low_reservoir@u and (exists v~Item that
                                            v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                or (empty_reservoir@u and (exists v~Item that
                                                      v in
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                          or
                                                          (at_max_drug_per_hour@u
                                                          and (exists v~Item that
                                                                v in
                                           I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))))
                                                                    >>
S [1365] accept AadlEvent via stop_button_pressed
Q [1366] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_16.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_16.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_16

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_16
By: reduce succession
P [1366] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1368] send new AadlEvent() via halt_infusion
Q [1369] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_16.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_16.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC1_16

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_16
By: reduce succession
P [1369] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1371] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Stopped)
Q [1373] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_16.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_16.4

Boss_Thread.i: <<Q3>> S4 <<Q>> in sequential composition for UC1_16

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_16
By: reduce succession
P [1373] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1375] send log_event.itm via log_event
Q [246] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_16.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC7.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC7

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC7
By: reduce succession
P [246] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (at_max_drug_per_hour@u and (exists v~Item that
                                  v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
                                      or (stop_button_pressed@u and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,u]]))))
                                                >>
S [1385] accept AadlEvent via start_button_pressed
Q [1386] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC7.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC7.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC7

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC7
By: reduce succession
P [1386] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1388] send new AadlEvent() via begin_infusion
Q [1389] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC7.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC7.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC7

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC7
By: reduce succession
P [1389] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1391] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Resumed)
Q [1393] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Resumed
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC7.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC7.4

Boss_Thread.i: <<Q3>> S4 <<Q>> in sequential composition for UC7

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC7
By: reduce succession
P [1393] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Resumed
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1395] send log_event.itm via log_event
Q [244] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC7.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC5.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC5

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC5
By: reduce succession
P [244] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_15_continue_basal) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                      or (low_reservoir@u and (exists v~Item that
                                            v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                or (empty_reservoir@u and (exists v~Item that
                                                      v in
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                          or
                                                          (at_max_drug_per_hour@u
                                                          and (exists v~Item that
                                                                v in
                                           I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))))
                                                                    >>
S [1405] accept AadlEvent via start_button_pressed
Q [1406] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC5.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC5.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC5

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC5
By: reduce succession
P [1406] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1408] send new AadlEvent() via begin_infusion
Q [1409] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC5.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC5.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC5

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC5
By: reduce succession
P [1409] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1411] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Start_Pressed)
Q [1413] << I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC5.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC5.4

Boss_Thread.i: <<Q3>> S4 <<Q>> in sequential composition for UC5

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC5
By: reduce succession
P [1413] << I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1415] send log_event.itm via log_event
Q [244] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC5.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC20.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC20

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC20
By: reduce succession
P [244] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (low_reservoir@now and (exists v~Item that
                                         v in I[[low_reservoir::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_15_continue_basal) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                      or (low_reservoir@u and (exists v~Item that
                                            v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                or (empty_reservoir@u and (exists v~Item that
                                                      v in
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                          or
                                                          (at_max_drug_per_hour@u
                                                          and (exists v~Item that
                                                                v in
                                           I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))))
                                                                    >>
S [1425] accept AadlEvent via low_reservoir
Q [1426] << low_reservoir@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC20.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC20.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC20

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC20
By: reduce succession
P [1426] << low_reservoir@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1428] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Low)
Q [1430] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC20.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC20.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC20

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC20
By: reduce succession
P [1430] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1432] send log_event.itm via log_event
Q [244] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC20.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC21.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC21

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC21
By: reduce succession
P [244] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (empty_reservoir@now and (exists v~Item that
                                           v in I[[empty_reservoir::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_15_continue_basal) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                      or (low_reservoir@u and (exists v~Item that
                                            v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                or (empty_reservoir@u and (exists v~Item that
                                                      v in
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                          or
                                                          (at_max_drug_per_hour@u
                                                          and (exists v~Item that
                                                                v in
                                           I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))))
                                                                    >>
S [1442] accept AadlEvent via empty_reservoir
Q [1443] << empty_reservoir@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC21.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC21.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC21

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC21
By: reduce succession
P [1443] << empty_reservoir@now >>
S [1444] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty)
Q [1446] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC21.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC21.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC21

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC21
By: reduce succession
P [1446] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>
S [1447] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC21.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC13

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13
By: reduce succession
P [244] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (at_max_drug_per_hour@now and (exists v~Item that
                                                v in
                                           I[[at_max_drug_per_hour::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_15_continue_basal) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                      or (low_reservoir@u and (exists v~Item that
                                            v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                or (empty_reservoir@u and (exists v~Item that
                                                      v in
                                                  I[[empty_reservoir::incomingBuffer::elements,u]]))
                                                          or
                                                          (at_max_drug_per_hour@u
                                                          and (exists v~Item that
                                                                v in
                                           I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))))
                                                                    >>
S [1457] accept AadlEvent via at_max_drug_per_hour
Q [1458] << at_max_drug_per_hour@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC13

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13
By: reduce succession
P [1458] << at_max_drug_per_hour@now >>
S [1459] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Maximum_Dose_Reached)
Q [1461] << I[[log_event::itm::value::what,now]] = LoggedEvent::Maximum_Dose_Reached >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC13

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13
By: reduce succession
P [1461] << I[[log_event::itm::value::what,now]] = LoggedEvent::Maximum_Dose_Reached >>
S [1462] send log_event.itm via log_event
Q [247] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_stop.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC13_stop

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13_stop
By: reduce succession
P [1467] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC13_KVO_until_stop) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or (start_button_pressed@u and (exists v~Item that
                                   v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                       or (low_reservoir@u and (exists v~Item that
                                             v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                 or (empty_reservoir@u and (exists v~Item that
                                                       v in
                                                I[[empty_reservoir::incomingBuffer::elements,u]]))))
                                                           >>
S [1472] accept AadlEvent via stop_button_pressed
Q [1473] << stop_button_pressed@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13_stop.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_stop.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC13_stop

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13_stop
By: reduce succession
P [1473] << stop_button_pressed@now >>
S [1474] send new AadlEvent() via halt_infusion
Q [1475] << stop_button_pressed@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13_stop.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_stop.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for EC13_stop

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13_stop
By: reduce succession
P [1475] << stop_button_pressed@now >>
S [1476] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Stopped)
Q [1478] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13_stop.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_stop.4

Boss_Thread.i: <<Q3>> S4 <<Q>> in sequential composition for EC13_stop

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13_stop
By: reduce succession
P [1478] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped >>
S [1479] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13_stop.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_start.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC13_start

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13_start
By: reduce succession
P [1484] << (start_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC13_KVO_until_stop) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or (start_button_pressed@u and (exists v~Item that
                                   v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                       or (low_reservoir@u and (exists v~Item that
                                             v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                 or (empty_reservoir@u and (exists v~Item that
                                                       v in
                                                I[[empty_reservoir::incomingBuffer::elements,u]]))))
                                                           >>
S [1489] accept AadlEvent via start_button_pressed
Q [1490] << start_button_pressed@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13_start.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_start.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC13_start

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13_start
By: reduce succession
P [1490] << start_button_pressed@now >>
S [1491] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Start_Pressed)
Q [1493] << I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13_start.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_start.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC13_start

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13_start
By: reduce succession
P [1493] << I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed >>
S [1494] send log_event.itm via log_event
Q [247] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13_start.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_low.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC13_low

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13_low
By: reduce succession
P [1499] << (low_reservoir@now and (exists v~Item that
                                      v in I[[low_reservoir::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC13_KVO_until_stop) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or (start_button_pressed@u and (exists v~Item that
                                   v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                       or (low_reservoir@u and (exists v~Item that
                                             v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                 or (empty_reservoir@u and (exists v~Item that
                                                       v in
                                                I[[empty_reservoir::incomingBuffer::elements,u]]))))
                                                           >>
S [1504] accept AadlEvent via low_reservoir
Q [1505] << low_reservoir@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13_low.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_low.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC13_low

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13_low
By: reduce succession
P [1505] << low_reservoir@now >>
S [1506] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Low)
Q [1508] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13_low.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_low.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC13_low

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13_low
By: reduce succession
P [1508] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low >>
S [1509] send log_event.itm via log_event
Q [247] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13_low.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_empty.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC13_empty

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13_empty
By: reduce succession
P [1514] << (empty_reservoir@now and (exists v~Item that
                                        v in I[[empty_reservoir::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC13_KVO_until_stop) ., now are
                   not ((stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                             or (start_button_pressed@u and (exists v~Item that
                                   v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                                       or (low_reservoir@u and (exists v~Item that
                                             v in I[[low_reservoir::incomingBuffer::elements,u]]))
                                                 or (empty_reservoir@u and (exists v~Item that
                                                       v in
                                                I[[empty_reservoir::incomingBuffer::elements,u]]))))
                                                           >>
S [1519] accept AadlEvent via empty_reservoir
Q [1520] << empty_reservoir@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13_empty.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_empty.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC13_empty

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13_empty
By: reduce succession
P [1520] << empty_reservoir@now >>
S [1521] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty)
Q [1523] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13_empty.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_empty.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC13_empty

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13_empty
By: reduce succession
P [1523] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>
S [1524] send log_event.itm via log_event
Q [247] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13_empty.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_after_stop.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC13_after_stop

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13_after_stop
By: reduce succession
P [246] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (at_max_drug_per_hour@now and (exists v~Item that
                                                v in
                                           I[[at_max_drug_per_hour::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (at_max_drug_per_hour@u and (exists v~Item that
                                  v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
                                      or (stop_button_pressed@u and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,u]]))))
                                                >>
S [1534] accept AadlEvent via at_max_drug_per_hour
Q [1535] << at_max_drug_per_hour@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13_after_stop.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_after_stop.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for EC13_after_stop

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13_after_stop
By: reduce succession
P [1535] << at_max_drug_per_hour@now >>
S [1536] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Maximum_Dose_Reached)
Q [1538] << I[[log_event::itm::value::what,now]] = LoggedEvent::Maximum_Dose_Reached >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13_after_stop.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC13_after_stop.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for EC13_after_stop

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC13_after_stop
By: reduce succession
P [1538] << I[[log_event::itm::value::what,now]] = LoggedEvent::Maximum_Dose_Reached >>
S [1539] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC13_after_stop.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_17a.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_17a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_17a
By: reduce succession
P [246] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (at_max_drug_per_hour@u and (exists v~Item that
                                  v in I[[at_max_drug_per_hour::incomingBuffer::elements,u]]))
                                      or (stop_button_pressed@u and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,u]]))))
                                                >>
S [1549] accept AadlEvent via stop_button_pressed
Q [1550] << stop_button_pressed@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_17a.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_17a.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_17a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_17a
By: reduce succession
P [1550] << stop_button_pressed@now >>
S [1551] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Ended)
Q [1553] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Ended >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_17a.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_17a.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for UC1_17a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_17a
By: reduce succession
P [1553] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Ended >>
S [1554] send log_event.itm via log_event
Q [248] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_17a.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_17.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_17

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_17
By: reduce succession
P [1559] << true >>
S [1563] assign display_message.itm.value := iPCA_Types::Message::Remove_Needle_Then_Press_Stop
Q [1564] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_17.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_17.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_17

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_17
By: reduce succession
P [1564] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
S [1565] send display_message.itm via display_message
Q [1566] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_17.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_17.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC1_17

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_17
By: reduce succession
P [1566] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
S [1567] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [1568] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_17.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_17.4

Boss_Thread.i: <<Q3>> S4 <<Q>> in sequential composition for UC1_17

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_17
By: reduce succession
P [1568] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [1569] send sound_type.itm via sound_type
Q [249] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_17.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_18.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_18

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_18
By: reduce succession
P [1574] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_17_remove_needle) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1579] accept AadlEvent via stop_button_pressed
Q [1580] << stop_button_pressed@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_18.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_18.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_18

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_18
By: reduce succession
P [1580] << stop_button_pressed@now >>
S [1581] assign display_message.itm.value :=
           iPCA_Types::Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush
Q [1583] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_18.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_18.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC1_18

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_18
By: reduce succession
P [1583] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
S [1584] send display_message.itm via display_message
Q [1585] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_18.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_18.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for UC1_18

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_18
By: reduce succession
P [1585] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
S [1586] assign vial_loaded.itm.value := false
Q [1587] << I[[vial_loaded::itm::value,now]] = false >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_18.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_18.5

Boss_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for UC1_18

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_18
By: reduce succession
P [1587] << I[[vial_loaded::itm::value,now]] = false >>
S [1588] send vial_loaded.itm via vial_loaded
Q [1589] << I[[vial_loaded::itm::value,now]] = false >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_18.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_18.6

Boss_Thread.i: <<Q5>> S6 <<Q6>> in sequential composition for UC1_18

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_18
By: reduce succession
P [1589] << I[[vial_loaded::itm::value,now]] = false >>
S [1590] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Needle_Removed)
Q [1592] << I[[log_event::itm::value::what,now]] = LoggedEvent::Needle_Removed >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_18.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_18.7

Boss_Thread.i: <<Q6>> S7 <<Q>> in sequential composition for UC1_18

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_18
By: reduce succession
P [1592] << I[[log_event::itm::value::what,now]] = LoggedEvent::Needle_Removed >>
S [1593] send log_event.itm via log_event
Q [250] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_18.7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC8_4.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC8_4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC8_4
By: reduce succession
P [1598] << (flush_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[flush_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_2_display_replace_vial) ., now are
                   not (flush_button_pressed@u and (exists v~Item that
                         v in I[[flush_button_pressed::incomingBuffer::elements,u]]))) >>
S [1603] accept AadlEvent via flush_button_pressed
Q [1604] << flush_button_pressed@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC8_4.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC8_4.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC8_4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC8_4
By: reduce succession
P [1604] << flush_button_pressed@now >>
S [1605] assign display_message.itm.value :=
           iPCA_Types::Message::Flushing_Press_Stop_To_End
Q [1607] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC8_4.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC8_4.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC8_4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC8_4
By: reduce succession
P [1607] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1608] send display_message.itm via display_message
Q [1609] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC8_4.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC8_4.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for UC8_4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC8_4
By: reduce succession
P [1609] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1610] send new AadlEvent() via begin_flushing
Q [1611] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC8_4.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC8_4.5

Boss_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for UC8_4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC8_4
By: reduce succession
P [1611] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1612] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Flushing_Started)
Q [1614] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Started >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC8_4.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC8_4.6

Boss_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for UC8_4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC8_4
By: reduce succession
P [1614] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Started >>
S [1615] send log_event.itm via log_event
Q [251] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC8_4.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC8_5.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC8_5

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC8_5
By: reduce succession
P [1620] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_5_flushing) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1625] accept AadlEvent via stop_button_pressed
Q [1626] << stop_button_pressed@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC8_5.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC8_5.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC8_5

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC8_5
By: reduce succession
P [1626] << stop_button_pressed@now >>
S [1627] assign display_message.itm.value :=
           iPCA_Types::Message::Remove_Flushing_Liquid_Then_Press_Stop
Q [1629] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC8_5.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC8_5.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC8_5

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC8_5
By: reduce succession
P [1629] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1630] send display_message.itm via display_message
Q [1631] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC8_5.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC8_5.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for UC8_5

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC8_5
By: reduce succession
P [1631] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1632] send new AadlEvent() via end_flushing
Q [1633] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC8_5.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC8_5.5

Boss_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for UC8_5

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC8_5
By: reduce succession
P [1633] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1634] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Flushing_Stopped)
Q [1636] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Stopped >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC8_5.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC8_5.6

Boss_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for UC8_5

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC8_5
By: reduce succession
P [1636] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Stopped >>
S [1637] send log_event.itm via log_event
Q [252] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC8_5.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_19.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_19

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_19
By: reduce succession
P [1642] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_18_display_remove_vial) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1647] accept AadlEvent via stop_button_pressed
Q [1648] << stop_button_pressed@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_19.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_19.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_19

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_19
By: reduce succession
P [1648] << stop_button_pressed@now >>
S [1649] assign display_message.itm.value := iPCA_Types::Message::turn_off
Q [1650] << I[[display_message::itm::value,now]] = Message::turn_off >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_19.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_19.3

Boss_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for UC1_19

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_19
By: reduce succession
P [1650] << I[[display_message::itm::value,now]] = Message::turn_off >>
S [1651] send display_message.itm via display_message
Q [1652] << I[[display_message::itm::value,now]] = Message::turn_off >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_19.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_19.4

Boss_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for UC1_19

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_19
By: reduce succession
P [1652] << I[[display_message::itm::value,now]] = Message::turn_off >>
S [1653] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Vial_Removed)
Q [1655] << I[[log_event::itm::value::what,now]] = LoggedEvent::Vial_Removed >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_19.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_19.5

Boss_Thread.i: <<Q4>> S5 <<Q>> in sequential composition for UC1_19

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_19
By: reduce succession
P [1655] << I[[log_event::itm::value::what,now]] = LoggedEvent::Vial_Removed >>
S [1656] send log_event.itm via log_event
Q [253] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_19.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_19a.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_19a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_19a
By: reduce succession
P [1661] << (turn_off@now and (exists v~Item that
                                 v in I[[turn_off::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_19_display_turn_off_pump) ., now are
                   not (turn_off@u and (exists v~Item that
                                          v in I[[turn_off::incomingBuffer::elements,u]]))) >>
S [1666] accept AadlEvent via turn_off
Q [1667] << turn_off@now >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_19a.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_19a.2

Boss_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for UC1_19a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_19a
By: reduce succession
P [1667] << turn_off@now >>
S [1668] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Turned_Off)
Q [1670] << I[[log_event::itm::value::what,now]] = LoggedEvent::Turned_Off >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_19a.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_19a.3

Boss_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for UC1_19a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_19a
By: reduce succession
P [1670] << I[[log_event::itm::value::what,now]] = LoggedEvent::Turned_Off >>
S [1671] send log_event.itm via log_event
Q [254] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_19a.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end BT_1.Boss_Thread.i
