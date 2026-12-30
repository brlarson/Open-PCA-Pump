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
P [195] << true >>
S [199] assign display_message.itm.value := iPCA_Types::Message::No_Message
Q [200] << I[[display_message::itm::value,now]] = Message::No_Message >>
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
P [200] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [201] send display_message.itm via display_message
Q [202] << I[[display_message::itm::value,now]] = Message::No_Message >>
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
P [202] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [203] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [204] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [204] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [205] send sound_type.itm via sound_type
Q [206] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [206] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [207] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Power_On)
Q [209] << I[[log_event::itm::value::what,now]] = LoggedEvent::Power_On >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_1.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_1.6

Boss_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for UC1_1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_1
By: reduce succession
P [209] << I[[log_event::itm::value::what,now]] = LoggedEvent::Power_On >>
S [210] send log_event.itm via log_event
Q [152] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_1.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::EC4.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for EC4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::EC4
By: reduce succession
P [215] << (post_fail@now and (exists v~Item that
                                 v in I[[post_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [220] accept AadlEvent via post_fail
Q [221] << post_fail@now >>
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
P [221] << post_fail@now >>
S [222] assign display_message.itm.value := iPCA_Types::Message::POST_failure
Q [223] << I[[display_message::itm::value,now]] = Message::POST_failure >>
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
P [223] << I[[display_message::itm::value,now]] = Message::POST_failure >>
S [224] send display_message.itm via display_message
Q [225] << I[[display_message::itm::value,now]] = Message::POST_failure >>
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
P [225] << I[[display_message::itm::value,now]] = Message::POST_failure >>
S [226] assign sound_type.itm.value := iPCA_Types::PcaSound::Beep
Q [227] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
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
P [227] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [228] send sound_type.itm via sound_type
Q [229] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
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
P [229] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [230] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::POST_Failed)
Q [232] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Failed >>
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
P [232] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Failed >>
S [233] send log_event.itm via log_event
Q [153] << true >>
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
P [238] << TimedOut({post_fail},2.0,now)
           and (forall u~Instant in birth(EC4_POST_fail) ., now are
                  not TimedOut({post_fail},2.0,u)) >>
S [243] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [244] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [244] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [245] send sound_type.itm via sound_type
Q [246] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [246] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [247] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [249] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [249] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [250] send log_event.itm via log_event
Q [185] << true >>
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
P [255] << (post_done@now and (exists v~Item that
                                 v in I[[post_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [260] accept AadlEvent via post_done
Q [261] << post_done@now >>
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
P [261] << post_done@now >>
S [262] assign display_message.itm.value := iPCA_Types::Message::If_Beep_Press_Stop_Button
Q [263] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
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
P [263] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
S [264] send display_message.itm via display_message
Q [265] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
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
P [265] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
S [266] assign sound_type.itm.value := iPCA_Types::PcaSound::Beep
Q [267] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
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
P [267] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [268] send sound_type.itm via sound_type
Q [269] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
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
P [269] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [270] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::POST_Passed)
Q [272] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Passed >>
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
P [272] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Passed >>
S [273] send log_event.itm via log_event
Q [154] << true >>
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
P [278] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [283] accept AadlEvent via stop_button_pressed
Q [284] << stop_button_pressed@now >>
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
P [284] << stop_button_pressed@now >>
S [285] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Audio_Confirmed)
Q [287] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Confirmed >>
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
P [287] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Confirmed >>
S [288] send log_event.itm via log_event
Q [156] << true >>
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
P [293] << TimedOut({post_done},10.0,now)
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [298] assign display_message.itm.value := iPCA_Types::Message::Sound_Failure
Q [299] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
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
P [299] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
S [300] send display_message.itm via display_message
Q [301] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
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
P [301] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
S [302] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [303] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [303] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [304] send sound_type.itm via sound_type
Q [305] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [305] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [306] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Audio_Not_Confirmed)
Q [308] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Not_Confirmed >>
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
P [308] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Not_Confirmed >>
S [309] send log_event.itm via log_event
Q [155] << true >>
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
P [314] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [319] accept AadlEvent via stop_button_pressed
Q [320] << stop_button_pressed@now >>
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
P [320] << stop_button_pressed@now >>
S [321] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [323] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [323] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [324] send log_event.itm via log_event
Q [185] << true >>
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
P [329] << TimedOut({post_done},15.0,now)
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [334] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [336] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [336] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [337] send log_event.itm via log_event
Q [185] << true >>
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
P [342] << true >>
S [346] assign display_message.itm.value := iPCA_Types::Message::Scan_Badge
Q [347] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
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
P [347] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [348] send display_message.itm via display_message
Q [349] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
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
P [349] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [350] send new AadlEvent() via do_scan
Q [157] << true >>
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
P [355] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_3_do_scan) ., now are
                  not (scan_done@u and (exists v~Item that
                                          v in I[[scan_done::incomingBuffer::elements,u]]))) >>
S [360] accept AadlEvent via scan_done
Q [361] << scan_done@now >>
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
P [361] << scan_done@now >>
S [362] send new AadlEvent() via authenticate_clinician
Q [363] << scan_done@now >>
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
P [363] << scan_done@now >>
S [364] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Badge_Scanned)
Q [366] << I[[log_event::itm::value::what,now]] = LoggedEvent::Badge_Scanned >>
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
P [366] << I[[log_event::itm::value::what,now]] = LoggedEvent::Badge_Scanned >>
S [367] send log_event.itm via log_event
Q [158] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_3a.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_4.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_4
By: reduce succession
P [372] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [377] accept AadlEvent via authentication_pass
Q [378] << authentication_pass@now >>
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
P [378] << authentication_pass@now >>
S [379] assign display_message.itm.value := iPCA_Types::Message::Scan_Wristband
Q [380] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [380] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [381] send display_message.itm via display_message
Q [382] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [382] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [383] send new AadlEvent() via do_scan
Q [384] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [384] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [385] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Authenticated)
Q [387] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Authenticated >>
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
P [387] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Authenticated >>
S [388] send log_event.itm via log_event
Q [160] << true >>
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
P [393] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [398] accept AadlEvent via authentication_fail
Q [399] << authentication_fail@now >>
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
P [399] << authentication_fail@now >>
S [400] assign display_message.itm.value := iPCA_Types::Message::Clinician_Not_Authenticated
Q [401] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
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
P [401] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
S [402] send display_message.itm via display_message
Q [403] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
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
P [403] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
S [404] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Not_Authenticated)
Q [406] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Not_Authenticated >>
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
P [406] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Not_Authenticated >>
S [407] send log_event.itm via log_event
Q [159] << true >>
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
P [412] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [417] accept AadlEvent via stop_button_pressed
Q [418] << stop_button_pressed@now >>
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
P [418] << stop_button_pressed@now >>
S [419] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [421] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [421] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [422] send log_event.itm via log_event
Q [185] << true >>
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
P [427] << TimedOut({authenticate_clinician},90.0,now)
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [432] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [434] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [434] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [435] send log_event.itm via log_event
Q [185] << true >>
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
P [440] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are
                  not (scan_done@u and (exists v~Item that
                                          v in I[[scan_done::incomingBuffer::elements,u]]))) >>
S [445] accept AadlEvent via scan_done
Q [446] << scan_done@now >>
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
P [446] << scan_done@now >>
S [447] send new AadlEvent() via authenticate_patient
Q [448] << scan_done@now >>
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
P [448] << scan_done@now >>
S [449] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Wristband_Scanned)
Q [451] << I[[log_event::itm::value::what,now]] = LoggedEvent::Wristband_Scanned >>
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
P [451] << I[[log_event::itm::value::what,now]] = LoggedEvent::Wristband_Scanned >>
S [452] send log_event.itm via log_event
Q [161] << true >>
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
P [457] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [462] accept AadlEvent via authentication_pass
Q [463] << authentication_pass@now >>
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
P [463] << authentication_pass@now >>
S [464] assign display_message.itm.value := iPCA_Types::Message::Scan_Rx
Q [465] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [465] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [466] send display_message.itm via display_message
Q [467] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [467] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [468] send new AadlEvent() via do_scan
Q [469] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [469] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [470] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Patient_Authenticated)
Q [472] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Authenticated >>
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
P [472] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Authenticated >>
S [473] send log_event.itm via log_event
Q [163] << true >>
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
P [478] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [483] accept AadlEvent via authentication_fail
Q [484] << authentication_fail@now >>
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
P [484] << authentication_fail@now >>
S [485] assign display_message.itm.value := iPCA_Types::Message::Patient_Not_Authenticated
Q [486] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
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
P [486] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
S [487] send display_message.itm via display_message
Q [488] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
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
P [488] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
S [489] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Patient_Not_Authenticated)
Q [491] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Not_Authenticated >>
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
P [491] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Not_Authenticated >>
S [492] send log_event.itm via log_event
Q [162] << true >>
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
P [497] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [502] accept AadlEvent via stop_button_pressed
Q [503] << stop_button_pressed@now >>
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
P [503] << stop_button_pressed@now >>
S [504] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [506] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [506] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [507] send log_event.itm via log_event
Q [185] << true >>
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
P [512] << TimedOut({authenticate_patient},90.0,now)
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [517] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [519] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [519] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [520] send log_event.itm via log_event
Q [185] << true >>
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
P [525] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are
                  not (scan_done@u and (exists v~Item that
                                          v in I[[scan_done::incomingBuffer::elements,u]]))) >>
S [530] accept AadlEvent via scan_done
Q [531] << scan_done@now >>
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
P [531] << scan_done@now >>
S [532] send new AadlEvent() via authenticate_prescription
Q [533] << scan_done@now >>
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
P [533] << scan_done@now >>
S [534] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Scanned)
Q [536] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Scanned >>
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
P [536] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Scanned >>
S [537] send log_event.itm via log_event
Q [164] << true >>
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
P [542] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [547] accept AadlEvent via authentication_pass
Q [548] << authentication_pass@now >>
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
P [548] << authentication_pass@now >>
S [549] send new AadlEvent() via check_prescription
Q [550] << authentication_pass@now >>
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
P [550] << authentication_pass@now >>
S [551] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Authenticated)
Q [553] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Authenticated >>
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
P [553] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Authenticated >>
S [554] send log_event.itm via log_event
Q [166] << true >>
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
P [559] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [564] accept AadlEvent via authentication_fail
Q [565] << authentication_fail@now >>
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
P [565] << authentication_fail@now >>
S [566] assign display_message.itm.value := iPCA_Types::Message::Prescription_Not_Authenticated
Q [567] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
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
P [567] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
S [568] send display_message.itm via display_message
Q [569] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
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
P [569] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
S [570] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Not_Authenticated)
Q [572] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Not_Authenticated >>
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
P [572] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Not_Authenticated >>
S [573] send log_event.itm via log_event
Q [165] << true >>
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
P [578] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [583] accept AadlEvent via stop_button_pressed
Q [584] << stop_button_pressed@now >>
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
P [584] << stop_button_pressed@now >>
S [585] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [587] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [587] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [588] send log_event.itm via log_event
Q [185] << true >>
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
P [593] << TimedOut({authenticate_prescription},90.0,now)
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [598] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [600] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [600] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [601] send log_event.itm via log_event
Q [185] << true >>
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
P [606] << (drug_not_in_library@now and (exists v~Item that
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
                                              I[[prescription_okay::incomingBuffer::elements,u]]))))
                                                          >>
S [611] accept AadlEvent via drug_not_in_library
Q [612] << drug_not_in_library@now >>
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
P [612] << drug_not_in_library@now >>
S [613] assign display_message.itm.value := iPCA_Types::Message::drug_not_in_library
Q [614] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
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
P [614] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
S [615] send display_message.itm via display_message
Q [616] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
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
P [616] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
S [617] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Drug_Not_In_Library)
Q [619] << I[[log_event::itm::value::what,now]] = LoggedEvent::Drug_Not_In_Library >>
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
P [619] << I[[log_event::itm::value::what,now]] = LoggedEvent::Drug_Not_In_Library >>
S [620] send log_event.itm via log_event
Q [167] << true >>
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
P [625] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [630] accept AadlEvent via stop_button_pressed
Q [631] << stop_button_pressed@now >>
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
P [631] << stop_button_pressed@now >>
S [632] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [634] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [634] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [635] send log_event.itm via log_event
Q [185] << true >>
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
P [640] << TimedOut({check_prescription},90.0,now)
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [645] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [647] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [647] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [648] send log_event.itm via log_event
Q [185] << true >>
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
P [653] << (hard_limit_violated@now and (exists v~Item that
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
                                              I[[prescription_okay::incomingBuffer::elements,u]]))))
                                                          >>
S [658] accept AadlEvent via hard_limit_violated
Q [659] << hard_limit_violated@now >>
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
P [659] << hard_limit_violated@now >>
S [660] assign display_message.itm.value := iPCA_Types::Message::hard_limit_violated
Q [661] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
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
P [661] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
S [662] send display_message.itm via display_message
Q [663] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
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
P [663] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
S [664] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Hard_Limit_Violated)
Q [666] << I[[log_event::itm::value::what,now]] = LoggedEvent::Hard_Limit_Violated >>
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
P [666] << I[[log_event::itm::value::what,now]] = LoggedEvent::Hard_Limit_Violated >>
S [667] send log_event.itm via log_event
Q [168] << true >>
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
P [672] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [677] accept AadlEvent via stop_button_pressed
Q [678] << stop_button_pressed@now >>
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
P [678] << stop_button_pressed@now >>
S [679] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [681] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [681] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [682] send log_event.itm via log_event
Q [185] << true >>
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
P [687] << TimedOut({hard_limit_violated},90.0,now)
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [692] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [694] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [694] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [695] send log_event.itm via log_event
Q [185] << true >>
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
P [700] << (reject_soft_limit_exception@now and (exists v~Item that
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
                                              I[[prescription_okay::incomingBuffer::elements,u]]))))
                                                          >>
S [705] accept AadlEvent via reject_soft_limit_exception
Q [706] << reject_soft_limit_exception@now >>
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
P [706] << reject_soft_limit_exception@now >>
S [707] assign display_message.itm.value := iPCA_Types::Message::Soft_Limit_Rejected
Q [708] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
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
P [708] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
S [709] send display_message.itm via display_message
Q [710] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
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
P [710] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
S [711] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Soft_Limit_Rejected)
Q [713] << I[[log_event::itm::value::what,now]] = LoggedEvent::Soft_Limit_Rejected >>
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
P [713] << I[[log_event::itm::value::what,now]] = LoggedEvent::Soft_Limit_Rejected >>
S [714] send log_event.itm via log_event
Q [169] << true >>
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
P [719] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [724] accept AadlEvent via stop_button_pressed
Q [725] << stop_button_pressed@now >>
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
P [725] << stop_button_pressed@now >>
S [726] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [728] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [728] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [729] send log_event.itm via log_event
Q [185] << true >>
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
P [734] << TimedOut({reject_soft_limit_exception},90.0,now)
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [739] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [741] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [741] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [742] send log_event.itm via log_event
Q [185] << true >>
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
P [747] << (prescription_okay@now and (exists v~Item that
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
                                              I[[prescription_okay::incomingBuffer::elements,u]]))))
                                                          >>
S [752] accept AadlEvent via prescription_okay
Q [753] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [753] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [755] assign display_message.itm.value := iPCA_Types::Message::Insert_Vial_and_Close_Door
Q [756] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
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
P [756] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [758] send display_message.itm via display_message
Q [759] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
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
P [759] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [761] send new AadlEvent() via begin_infusion
Q [762] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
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
P [762] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [764] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Approved)
Q [766] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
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
P [766] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [768] send log_event.itm via log_event
Q [171] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [171] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (door_closed@now and (exists v~Item that
                                       v in I[[door_closed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are
                  not (door_closed@u and (exists v~Item that
                                            v in I[[door_closed::incomingBuffer::elements,u]]))) >>
S [778] accept AadlEvent via door_closed
Q [779] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [779] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [781] assign display_message.itm.value := iPCA_Types::Message::Attach_Tube
Q [782] << I[[display_message::itm::value,now]] = Message::Attach_Tube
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
P [782] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [784] send display_message.itm via display_message
Q [785] << I[[display_message::itm::value,now]] = Message::Attach_Tube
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
P [785] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [787] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Door_Closed)
Q [789] << I[[log_event::itm::value::what,now]] = LoggedEvent::Door_Closed
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_10.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_10.5

Boss_Thread.i: <<Q4>> S5 <<Q>> in sequential composition for UC1_10

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_10
By: reduce succession
P [789] << I[[log_event::itm::value::what,now]] = LoggedEvent::Door_Closed
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [791] send log_event.itm via log_event
Q [173] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_10.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_11.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_11

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_11
By: reduce succession
P [173] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({door_closed},20.0,now)
           and (forall u~Instant in birth(UC1_11_display_attach_tube) ., now are
                  not TimedOut({door_closed},20.0,u)) >>
S [801] assign display_message.itm.value := iPCA_Types::Message::Press_start_to_begin_priming
Q [802] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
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
P [802] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [804] send display_message.itm via display_message
Q [805] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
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
P [805] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [807] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Ready_To_Prime)
Q [809] << I[[log_event::itm::value::what,now]] = LoggedEvent::Ready_To_Prime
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
P [809] << I[[log_event::itm::value::what,now]] = LoggedEvent::Ready_To_Prime
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [811] send log_event.itm via log_event
Q [175] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [175] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are
                  not (start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))) >>
S [821] accept AadlEvent via start_button_pressed
Q [822] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [822] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [824] assign display_message.itm.value := iPCA_Types::Message::Press_stop_to_end_priming
Q [825] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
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
P [825] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [827] send display_message.itm via display_message
Q [828] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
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
P [828] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [830] send new AadlEvent() via begin_priming
Q [831] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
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
P [831] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [833] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Started)
Q [835] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Started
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
P [835] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Started
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [837] send log_event.itm via log_event
Q [177] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [177] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [847] accept AadlEvent via stop_button_pressed
Q [848] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [848] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [850] assign display_message.itm.value := iPCA_Types::Message::Insert_Needle_Then_Press_Start
Q [851] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [851] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [853] send display_message.itm via display_message
Q [854] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [854] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [856] send new AadlEvent() via end_priming
Q [857] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [857] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [859] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Stopped)
Q [861] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Stopped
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
P [861] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Stopped
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [863] send log_event.itm via log_event
Q [180] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [177] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({begin_priming},6.0,now)
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [873] assign display_message.itm.value := iPCA_Types::Message::Priming_Failure
Q [874] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [874] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [875] send display_message.itm via display_message
Q [876] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [876] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [877] send new AadlEvent() via end_priming
Q [878] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [878] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [879] send new AadlEvent() via priming_failure
Q [880] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [880] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [881] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Failed)
Q [883] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Failed >>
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
P [883] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Failed >>
S [884] send log_event.itm via log_event
Q [178] << true >>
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
P [889] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},90.0,u))) >>
S [894] accept AadlEvent via stop_button_pressed
Q [895] << stop_button_pressed@now >>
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
P [895] << stop_button_pressed@now >>
S [896] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [898] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [898] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [899] send log_event.itm via log_event
Q [185] << true >>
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
P [904] << TimedOut({begin_priming},90.0,now)
           and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},90.0,u))) >>
S [909] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [911] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [911] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [912] send log_event.itm via log_event
Q [185] << true >>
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
P [180] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are
                  not (start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))) >>
S [922] accept AadlEvent via start_button_pressed
Q [923] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [923] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [925] send new AadlEvent() via begin_infusion
Q [926] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [926] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [928] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Started)
Q [930] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started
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
P [930] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [932] send log_event.itm via log_event
Q [182] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_15.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_16.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_16

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_16
By: reduce succession
P [182] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_15_continue_basal) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [942] accept AadlEvent via stop_button_pressed
Q [943] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [943] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [945] send new AadlEvent() via halt_infusion
Q [946] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [946] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [948] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Stopped)
Q [950] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped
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
P [950] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [952] send log_event.itm via log_event
Q [184] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [184] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (stop_button_pressed@u and (exists v~Item that
                                  v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [962] accept AadlEvent via start_button_pressed
Q [963] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [963] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [965] send new AadlEvent() via begin_infusion
Q [966] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [966] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [968] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Resumed)
Q [970] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Resumed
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
P [970] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Resumed
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [972] send log_event.itm via log_event
Q [182] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [182] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_15_continue_basal) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [982] accept AadlEvent via start_button_pressed
Q [983] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [983] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [985] send new AadlEvent() via begin_infusion
Q [986] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [986] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [988] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Start_Pressed)
Q [990] << I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed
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
P [990] << I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [992] send log_event.itm via log_event
Q [182] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC5.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_17a.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_17a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_17a
By: reduce succession
P [184] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (stop_button_pressed@u and (exists v~Item that
                                  v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [1002] accept AadlEvent via stop_button_pressed
Q [1003] << stop_button_pressed@now >>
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
P [1003] << stop_button_pressed@now >>
S [1004] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Ended)
Q [1006] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Ended >>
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
P [1006] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Ended >>
S [1007] send log_event.itm via log_event
Q [185] << true >>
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
P [1012] << true >>
S [1016] assign display_message.itm.value := iPCA_Types::Message::Remove_Needle_Then_Press_Stop
Q [1017] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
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
P [1017] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
S [1018] send display_message.itm via display_message
Q [1019] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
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
P [1019] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
S [1020] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [1021] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [1021] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [1022] send sound_type.itm via sound_type
Q [186] << true >>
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
P [1027] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_17_remove_needle) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1032] accept AadlEvent via stop_button_pressed
Q [1033] << stop_button_pressed@now >>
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
P [1033] << stop_button_pressed@now >>
S [1034] assign display_message.itm.value :=
           iPCA_Types::Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush
Q [1036] << I[[display_message::itm::value,now]] =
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
P [1036] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
S [1037] send display_message.itm via display_message
Q [1038] << I[[display_message::itm::value,now]] =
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
P [1038] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
S [1039] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Needle_Removed)
Q [1041] << I[[log_event::itm::value::what,now]] = LoggedEvent::Needle_Removed >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_18.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_18.5

Boss_Thread.i: <<Q4>> S5 <<Q>> in sequential composition for UC1_18

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_18
By: reduce succession
P [1041] << I[[log_event::itm::value::what,now]] = LoggedEvent::Needle_Removed >>
S [1042] send log_event.itm via log_event
Q [187] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_18.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC8_4.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC8_4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC8_4
By: reduce succession
P [1047] << (flush_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[flush_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_2_display_replace_vial) ., now are
                   not (flush_button_pressed@u and (exists v~Item that
                         v in I[[flush_button_pressed::incomingBuffer::elements,u]]))) >>
S [1052] accept AadlEvent via flush_button_pressed
Q [1053] << flush_button_pressed@now >>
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
P [1053] << flush_button_pressed@now >>
S [1054] assign display_message.itm.value :=
           iPCA_Types::Message::Flushing_Press_Stop_To_End
Q [1056] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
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
P [1056] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1057] send display_message.itm via display_message
Q [1058] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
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
P [1058] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1059] send new AadlEvent() via begin_flushing
Q [1060] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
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
P [1060] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1061] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Flushing_Started)
Q [1063] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Started >>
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
P [1063] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Started >>
S [1064] send log_event.itm via log_event
Q [188] << true >>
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
P [1069] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_5_flushing) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1074] accept AadlEvent via stop_button_pressed
Q [1075] << stop_button_pressed@now >>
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
P [1075] << stop_button_pressed@now >>
S [1076] assign display_message.itm.value :=
           iPCA_Types::Message::Remove_Flushing_Liquid_Then_Press_Stop
Q [1078] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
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
P [1078] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1079] send display_message.itm via display_message
Q [1080] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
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
P [1080] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1081] send new AadlEvent() via end_flushing
Q [1082] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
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
P [1082] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1083] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Flushing_Stopped)
Q [1085] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Stopped >>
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
P [1085] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Stopped >>
S [1086] send log_event.itm via log_event
Q [189] << true >>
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
P [1091] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_18_display_remove_vial) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1096] accept AadlEvent via stop_button_pressed
Q [1097] << stop_button_pressed@now >>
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
P [1097] << stop_button_pressed@now >>
S [1098] assign display_message.itm.value := iPCA_Types::Message::turn_off
Q [1099] << I[[display_message::itm::value,now]] = Message::turn_off >>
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
P [1099] << I[[display_message::itm::value,now]] = Message::turn_off >>
S [1100] send display_message.itm via display_message
Q [1101] << I[[display_message::itm::value,now]] = Message::turn_off >>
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
P [1101] << I[[display_message::itm::value,now]] = Message::turn_off >>
S [1102] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Vial_Removed)
Q [1104] << I[[log_event::itm::value::what,now]] = LoggedEvent::Vial_Removed >>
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
P [1104] << I[[log_event::itm::value::what,now]] = LoggedEvent::Vial_Removed >>
S [1105] send log_event.itm via log_event
Q [190] << true >>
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
P [1110] << (turn_off@now and (exists v~Item that
                                 v in I[[turn_off::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_19_display_turn_off_pump) ., now are
                   not (turn_off@u and (exists v~Item that
                                          v in I[[turn_off::incomingBuffer::elements,u]]))) >>
S [1115] accept AadlEvent via turn_off
Q [1116] << turn_off@now >>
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
P [1116] << turn_off@now >>
S [1117] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Turned_Off)
Q [1119] << I[[log_event::itm::value::what,now]] = LoggedEvent::Turned_Off >>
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
P [1119] << I[[log_event::itm::value::what,now]] = LoggedEvent::Turned_Off >>
S [1120] send log_event.itm via log_event
Q [191] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_19a.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end BT_1.Boss_Thread.i
