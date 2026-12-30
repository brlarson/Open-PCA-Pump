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
P [215] << true >>
S [219] assign display_message.itm.value := iPCA_Types::Message::No_Message
Q [220] << I[[display_message::itm::value,now]] = Message::No_Message >>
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
P [220] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [221] send display_message.itm via display_message
Q [222] << I[[display_message::itm::value,now]] = Message::No_Message >>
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
P [222] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [223] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [224] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [224] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [225] send sound_type.itm via sound_type
Q [226] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [226] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [227] assign vial_loaded.itm.value := false
Q [228] << I[[vial_loaded::itm::value,now]] = false >>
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
P [228] << I[[vial_loaded::itm::value,now]] = false >>
S [229] send vial_loaded.itm via vial_loaded
Q [230] << I[[vial_loaded::itm::value,now]] = false >>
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
P [230] << I[[vial_loaded::itm::value,now]] = false >>
S [231] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Power_On)
Q [233] << I[[log_event::itm::value::what,now]] = LoggedEvent::Power_On >>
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
P [233] << I[[log_event::itm::value::what,now]] = LoggedEvent::Power_On >>
S [234] send log_event.itm via log_event
Q [172] << true >>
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
P [239] << (post_fail@now and (exists v~Item that
                                 v in I[[post_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [244] accept AadlEvent via post_fail
Q [245] << post_fail@now >>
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
P [245] << post_fail@now >>
S [246] assign display_message.itm.value := iPCA_Types::Message::POST_failure
Q [247] << I[[display_message::itm::value,now]] = Message::POST_failure >>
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
P [247] << I[[display_message::itm::value,now]] = Message::POST_failure >>
S [248] send display_message.itm via display_message
Q [249] << I[[display_message::itm::value,now]] = Message::POST_failure >>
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
P [249] << I[[display_message::itm::value,now]] = Message::POST_failure >>
S [250] assign sound_type.itm.value := iPCA_Types::PcaSound::Beep
Q [251] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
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
P [251] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [252] send sound_type.itm via sound_type
Q [253] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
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
P [253] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [254] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::POST_Failed)
Q [256] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Failed >>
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
P [256] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Failed >>
S [257] send log_event.itm via log_event
Q [173] << true >>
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
P [262] << TimedOut({post_fail},2.0,now)
           and (forall u~Instant in birth(EC4_POST_fail) ., now are
                  not TimedOut({post_fail},2.0,u)) >>
S [267] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [268] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [268] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [269] send sound_type.itm via sound_type
Q [270] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [270] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [271] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [273] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [273] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [274] send log_event.itm via log_event
Q [205] << true >>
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
P [279] << (post_done@now and (exists v~Item that
                                 v in I[[post_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [284] accept AadlEvent via post_done
Q [285] << post_done@now >>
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
P [285] << post_done@now >>
S [286] assign display_message.itm.value := iPCA_Types::Message::If_Beep_Press_Stop_Button
Q [287] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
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
P [287] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
S [288] send display_message.itm via display_message
Q [289] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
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
P [289] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
S [290] assign sound_type.itm.value := iPCA_Types::PcaSound::Beep
Q [291] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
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
P [291] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [292] send sound_type.itm via sound_type
Q [293] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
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
P [293] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [294] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::POST_Passed)
Q [296] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Passed >>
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
P [296] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Passed >>
S [297] send log_event.itm via log_event
Q [174] << true >>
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
P [302] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [307] accept AadlEvent via stop_button_pressed
Q [308] << stop_button_pressed@now >>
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
P [308] << stop_button_pressed@now >>
S [309] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Audio_Confirmed)
Q [311] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Confirmed >>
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
P [311] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Confirmed >>
S [312] send log_event.itm via log_event
Q [176] << true >>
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
P [317] << TimedOut({post_done},10.0,now)
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [322] assign display_message.itm.value := iPCA_Types::Message::Sound_Failure
Q [323] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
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
P [323] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
S [324] send display_message.itm via display_message
Q [325] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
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
P [325] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
S [326] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [327] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [327] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [328] send sound_type.itm via sound_type
Q [329] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [329] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [330] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Audio_Not_Confirmed)
Q [332] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Not_Confirmed >>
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
P [332] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Not_Confirmed >>
S [333] send log_event.itm via log_event
Q [175] << true >>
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
P [338] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [343] accept AadlEvent via stop_button_pressed
Q [344] << stop_button_pressed@now >>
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
P [344] << stop_button_pressed@now >>
S [345] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [347] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [347] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [348] send log_event.itm via log_event
Q [205] << true >>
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
P [353] << TimedOut({post_done},15.0,now)
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [358] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [360] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [360] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [361] send log_event.itm via log_event
Q [205] << true >>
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
P [366] << true >>
S [370] assign display_message.itm.value := iPCA_Types::Message::Scan_Badge
Q [371] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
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
P [371] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [372] send display_message.itm via display_message
Q [373] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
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
P [373] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [374] send new AadlEvent() via do_scan
Q [177] << true >>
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
P [379] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_3_do_scan) ., now are
                  not (scan_done@u and (exists v~Item that
                                          v in I[[scan_done::incomingBuffer::elements,u]]))) >>
S [384] accept AadlEvent via scan_done
Q [385] << scan_done@now >>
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
P [385] << scan_done@now >>
S [386] send new AadlEvent() via authenticate_clinician
Q [387] << scan_done@now >>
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
P [387] << scan_done@now >>
S [388] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Badge_Scanned)
Q [390] << I[[log_event::itm::value::what,now]] = LoggedEvent::Badge_Scanned >>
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
P [390] << I[[log_event::itm::value::what,now]] = LoggedEvent::Badge_Scanned >>
S [391] send log_event.itm via log_event
Q [178] << true >>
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
P [396] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [401] accept AadlEvent via authentication_pass
Q [402] << authentication_pass@now >>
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
P [402] << authentication_pass@now >>
S [403] assign display_message.itm.value := iPCA_Types::Message::Scan_Wristband
Q [404] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [404] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [405] send display_message.itm via display_message
Q [406] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [406] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [407] send new AadlEvent() via do_scan
Q [408] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [408] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [409] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Authenticated)
Q [411] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Authenticated >>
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
P [411] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Authenticated >>
S [412] send log_event.itm via log_event
Q [180] << true >>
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
P [417] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [422] accept AadlEvent via authentication_fail
Q [423] << authentication_fail@now >>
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
P [423] << authentication_fail@now >>
S [424] assign display_message.itm.value := iPCA_Types::Message::Clinician_Not_Authenticated
Q [425] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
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
P [425] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
S [426] send display_message.itm via display_message
Q [427] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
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
P [427] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
S [428] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Not_Authenticated)
Q [430] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Not_Authenticated >>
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
P [430] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Not_Authenticated >>
S [431] send log_event.itm via log_event
Q [179] << true >>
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
P [436] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [441] accept AadlEvent via stop_button_pressed
Q [442] << stop_button_pressed@now >>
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
P [442] << stop_button_pressed@now >>
S [443] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [445] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [445] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [446] send log_event.itm via log_event
Q [205] << true >>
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
P [451] << TimedOut({authenticate_clinician},90.0,now)
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [456] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [458] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [458] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [459] send log_event.itm via log_event
Q [205] << true >>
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
P [464] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are
                  not (scan_done@u and (exists v~Item that
                                          v in I[[scan_done::incomingBuffer::elements,u]]))) >>
S [469] accept AadlEvent via scan_done
Q [470] << scan_done@now >>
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
P [470] << scan_done@now >>
S [471] send new AadlEvent() via authenticate_patient
Q [472] << scan_done@now >>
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
P [472] << scan_done@now >>
S [473] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Wristband_Scanned)
Q [475] << I[[log_event::itm::value::what,now]] = LoggedEvent::Wristband_Scanned >>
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
P [475] << I[[log_event::itm::value::what,now]] = LoggedEvent::Wristband_Scanned >>
S [476] send log_event.itm via log_event
Q [181] << true >>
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
P [481] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [486] accept AadlEvent via authentication_pass
Q [487] << authentication_pass@now >>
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
P [487] << authentication_pass@now >>
S [488] assign display_message.itm.value := iPCA_Types::Message::Scan_Rx
Q [489] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [489] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [490] send display_message.itm via display_message
Q [491] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [491] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [492] send new AadlEvent() via do_scan
Q [493] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [493] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [494] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Patient_Authenticated)
Q [496] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Authenticated >>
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
P [496] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Authenticated >>
S [497] send log_event.itm via log_event
Q [183] << true >>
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
P [502] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [507] accept AadlEvent via authentication_fail
Q [508] << authentication_fail@now >>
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
P [508] << authentication_fail@now >>
S [509] assign display_message.itm.value := iPCA_Types::Message::Patient_Not_Authenticated
Q [510] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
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
P [510] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
S [511] send display_message.itm via display_message
Q [512] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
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
P [512] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
S [513] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Patient_Not_Authenticated)
Q [515] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Not_Authenticated >>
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
P [515] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Not_Authenticated >>
S [516] send log_event.itm via log_event
Q [182] << true >>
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
P [521] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [526] accept AadlEvent via stop_button_pressed
Q [527] << stop_button_pressed@now >>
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
P [527] << stop_button_pressed@now >>
S [528] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [530] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [530] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [531] send log_event.itm via log_event
Q [205] << true >>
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
P [536] << TimedOut({authenticate_patient},90.0,now)
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [541] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [543] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [543] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [544] send log_event.itm via log_event
Q [205] << true >>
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
P [549] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are
                  not (scan_done@u and (exists v~Item that
                                          v in I[[scan_done::incomingBuffer::elements,u]]))) >>
S [554] accept AadlEvent via scan_done
Q [555] << scan_done@now >>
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
P [555] << scan_done@now >>
S [556] send new AadlEvent() via authenticate_prescription
Q [557] << scan_done@now >>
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
P [557] << scan_done@now >>
S [558] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Scanned)
Q [560] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Scanned >>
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
P [560] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Scanned >>
S [561] send log_event.itm via log_event
Q [184] << true >>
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
P [566] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [571] accept AadlEvent via authentication_pass
Q [572] << authentication_pass@now >>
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
P [572] << authentication_pass@now >>
S [573] send new AadlEvent() via check_prescription
Q [574] << authentication_pass@now >>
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
P [574] << authentication_pass@now >>
S [575] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Authenticated)
Q [577] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Authenticated >>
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
P [577] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Authenticated >>
S [578] send log_event.itm via log_event
Q [186] << true >>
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
P [583] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [588] accept AadlEvent via authentication_fail
Q [589] << authentication_fail@now >>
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
P [589] << authentication_fail@now >>
S [590] assign display_message.itm.value := iPCA_Types::Message::Prescription_Not_Authenticated
Q [591] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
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
P [591] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
S [592] send display_message.itm via display_message
Q [593] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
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
P [593] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
S [594] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Not_Authenticated)
Q [596] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Not_Authenticated >>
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
P [596] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Not_Authenticated >>
S [597] send log_event.itm via log_event
Q [185] << true >>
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
P [602] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [607] accept AadlEvent via stop_button_pressed
Q [608] << stop_button_pressed@now >>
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
P [608] << stop_button_pressed@now >>
S [609] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [611] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [611] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [612] send log_event.itm via log_event
Q [205] << true >>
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
P [617] << TimedOut({authenticate_prescription},90.0,now)
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [622] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [624] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [624] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [625] send log_event.itm via log_event
Q [205] << true >>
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
P [630] << (drug_not_in_library@now and (exists v~Item that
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
S [635] accept AadlEvent via drug_not_in_library
Q [636] << drug_not_in_library@now >>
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
P [636] << drug_not_in_library@now >>
S [637] assign display_message.itm.value := iPCA_Types::Message::drug_not_in_library
Q [638] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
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
P [638] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
S [639] send display_message.itm via display_message
Q [640] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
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
P [640] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
S [641] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Drug_Not_In_Library)
Q [643] << I[[log_event::itm::value::what,now]] = LoggedEvent::Drug_Not_In_Library >>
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
P [643] << I[[log_event::itm::value::what,now]] = LoggedEvent::Drug_Not_In_Library >>
S [644] send log_event.itm via log_event
Q [187] << true >>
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
P [649] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [654] accept AadlEvent via stop_button_pressed
Q [655] << stop_button_pressed@now >>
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
P [655] << stop_button_pressed@now >>
S [656] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [658] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [658] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [659] send log_event.itm via log_event
Q [205] << true >>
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
P [664] << TimedOut({check_prescription},90.0,now)
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [669] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [671] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [671] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [672] send log_event.itm via log_event
Q [205] << true >>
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
P [677] << (hard_limit_violated@now and (exists v~Item that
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
S [682] accept AadlEvent via hard_limit_violated
Q [683] << hard_limit_violated@now >>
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
P [683] << hard_limit_violated@now >>
S [684] assign display_message.itm.value := iPCA_Types::Message::hard_limit_violated
Q [685] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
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
P [685] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
S [686] send display_message.itm via display_message
Q [687] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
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
P [687] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
S [688] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Hard_Limit_Violated)
Q [690] << I[[log_event::itm::value::what,now]] = LoggedEvent::Hard_Limit_Violated >>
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
P [690] << I[[log_event::itm::value::what,now]] = LoggedEvent::Hard_Limit_Violated >>
S [691] send log_event.itm via log_event
Q [188] << true >>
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
P [696] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [701] accept AadlEvent via stop_button_pressed
Q [702] << stop_button_pressed@now >>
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
P [702] << stop_button_pressed@now >>
S [703] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [705] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [705] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [706] send log_event.itm via log_event
Q [205] << true >>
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
P [711] << TimedOut({hard_limit_violated},90.0,now)
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [716] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [718] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [718] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [719] send log_event.itm via log_event
Q [205] << true >>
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
P [724] << (reject_soft_limit_exception@now and (exists v~Item that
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
S [729] accept AadlEvent via reject_soft_limit_exception
Q [730] << reject_soft_limit_exception@now >>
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
P [730] << reject_soft_limit_exception@now >>
S [731] assign display_message.itm.value := iPCA_Types::Message::Soft_Limit_Rejected
Q [732] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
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
P [732] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
S [733] send display_message.itm via display_message
Q [734] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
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
P [734] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
S [735] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Soft_Limit_Rejected)
Q [737] << I[[log_event::itm::value::what,now]] = LoggedEvent::Soft_Limit_Rejected >>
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
P [737] << I[[log_event::itm::value::what,now]] = LoggedEvent::Soft_Limit_Rejected >>
S [738] send log_event.itm via log_event
Q [189] << true >>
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
P [743] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [748] accept AadlEvent via stop_button_pressed
Q [749] << stop_button_pressed@now >>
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
P [749] << stop_button_pressed@now >>
S [750] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [752] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [752] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [753] send log_event.itm via log_event
Q [205] << true >>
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
P [758] << TimedOut({reject_soft_limit_exception},90.0,now)
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [763] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [765] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [765] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [766] send log_event.itm via log_event
Q [205] << true >>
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
P [771] << (prescription_okay@now and (exists v~Item that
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
S [776] accept AadlEvent via prescription_okay
Q [777] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [777] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [779] assign display_message.itm.value := iPCA_Types::Message::Insert_Vial_and_Close_Door
Q [780] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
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
P [780] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [782] send display_message.itm via display_message
Q [783] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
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
P [783] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [785] send new AadlEvent() via begin_infusion
Q [786] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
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
P [786] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [788] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Approved)
Q [790] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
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
P [790] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [792] send log_event.itm via log_event
Q [191] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [191] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (door_closed@now and (exists v~Item that
                                       v in I[[door_closed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are
                  not (door_closed@u and (exists v~Item that
                                            v in I[[door_closed::incomingBuffer::elements,u]]))) >>
S [802] accept AadlEvent via door_closed
Q [803] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [803] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [805] assign display_message.itm.value := iPCA_Types::Message::Attach_Tube
Q [806] << I[[display_message::itm::value,now]] = Message::Attach_Tube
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
P [806] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [808] send display_message.itm via display_message
Q [809] << I[[display_message::itm::value,now]] = Message::Attach_Tube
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
P [809] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [811] assign vial_loaded.itm.value := true
Q [812] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [812] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [814] send vial_loaded.itm via vial_loaded
Q [815] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [815] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [817] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Door_Closed)
Q [819] << I[[log_event::itm::value::what,now]] = LoggedEvent::Door_Closed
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
P [819] << I[[log_event::itm::value::what,now]] = LoggedEvent::Door_Closed
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [821] send log_event.itm via log_event
Q [193] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [193] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({door_closed},20.0,now)
           and (forall u~Instant in birth(UC1_11_display_attach_tube) ., now are
                  not TimedOut({door_closed},20.0,u)) >>
S [831] assign display_message.itm.value := iPCA_Types::Message::Press_start_to_begin_priming
Q [832] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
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
P [832] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [834] send display_message.itm via display_message
Q [835] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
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
P [835] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [837] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Ready_To_Prime)
Q [839] << I[[log_event::itm::value::what,now]] = LoggedEvent::Ready_To_Prime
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
P [839] << I[[log_event::itm::value::what,now]] = LoggedEvent::Ready_To_Prime
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [841] send log_event.itm via log_event
Q [195] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [195] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are
                  not (start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))) >>
S [851] accept AadlEvent via start_button_pressed
Q [852] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [852] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [854] assign display_message.itm.value := iPCA_Types::Message::Press_stop_to_end_priming
Q [855] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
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
P [855] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [857] send display_message.itm via display_message
Q [858] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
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
P [858] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [860] send new AadlEvent() via begin_priming
Q [861] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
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
P [861] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [863] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Started)
Q [865] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Started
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
P [865] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Started
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [867] send log_event.itm via log_event
Q [197] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [197] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [877] accept AadlEvent via stop_button_pressed
Q [878] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [878] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [880] assign display_message.itm.value := iPCA_Types::Message::Insert_Needle_Then_Press_Start
Q [881] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [881] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [883] send display_message.itm via display_message
Q [884] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [884] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [886] send new AadlEvent() via end_priming
Q [887] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [887] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [889] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Stopped)
Q [891] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Stopped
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
P [891] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Stopped
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [893] send log_event.itm via log_event
Q [200] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [197] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({begin_priming},6.0,now)
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [903] assign display_message.itm.value := iPCA_Types::Message::Priming_Failure
Q [904] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [904] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [905] send display_message.itm via display_message
Q [906] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [906] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [907] send new AadlEvent() via end_priming
Q [908] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [908] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [909] send new AadlEvent() via priming_failure
Q [910] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [910] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [911] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Failed)
Q [913] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Failed >>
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
P [913] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Failed >>
S [914] send log_event.itm via log_event
Q [198] << true >>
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
P [919] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},90.0,u))) >>
S [924] accept AadlEvent via stop_button_pressed
Q [925] << stop_button_pressed@now >>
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
P [925] << stop_button_pressed@now >>
S [926] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [928] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [928] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [929] send log_event.itm via log_event
Q [205] << true >>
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
P [934] << TimedOut({begin_priming},90.0,now)
           and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},90.0,u))) >>
S [939] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [941] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [941] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [942] send log_event.itm via log_event
Q [205] << true >>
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
P [200] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are
                  not (start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))) >>
S [952] accept AadlEvent via start_button_pressed
Q [953] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [953] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [955] send new AadlEvent() via begin_infusion
Q [956] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [956] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [958] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Started)
Q [960] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started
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
P [960] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [962] send log_event.itm via log_event
Q [202] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [202] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
                                                I[[empty_reservoir::incomingBuffer::elements,u]]))))
                                                          >>
S [972] accept AadlEvent via stop_button_pressed
Q [973] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [973] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [975] send new AadlEvent() via halt_infusion
Q [976] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [976] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [978] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Stopped)
Q [980] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped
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
P [980] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [982] send log_event.itm via log_event
Q [204] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [204] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (stop_button_pressed@u and (exists v~Item that
                                  v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [992] accept AadlEvent via start_button_pressed
Q [993] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [993] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [995] send new AadlEvent() via begin_infusion
Q [996] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [996] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [998] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Resumed)
Q [1000] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Resumed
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
P [1000] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Resumed
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1002] send log_event.itm via log_event
Q [202] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [202] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
                                                I[[empty_reservoir::incomingBuffer::elements,u]]))))
                                                          >>
S [1012] accept AadlEvent via start_button_pressed
Q [1013] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1013] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1015] send new AadlEvent() via begin_infusion
Q [1016] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1016] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1018] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Start_Pressed)
Q [1020] << I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed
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
P [1020] << I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1022] send log_event.itm via log_event
Q [202] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [202] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
                                                I[[empty_reservoir::incomingBuffer::elements,u]]))))
                                                          >>
S [1032] accept AadlEvent via low_reservoir
Q [1033] << low_reservoir@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1033] << low_reservoir@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1035] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Low)
Q [1037] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low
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
P [1037] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1039] send log_event.itm via log_event
Q [202] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [202] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
                                                I[[empty_reservoir::incomingBuffer::elements,u]]))))
                                                          >>
S [1049] accept AadlEvent via empty_reservoir
Q [1050] << empty_reservoir@now >>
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
P [1050] << empty_reservoir@now >>
S [1051] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty)
Q [1053] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>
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
P [1053] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>
S [1054] send log_event.itm via log_event
Q [205] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::EC21.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Boss_Thread.i::UC1_17a.1

Boss_Thread.i: <<P>> S1 <<Q1>> in sequential composition for UC1_17a

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Boss_Thread.i::UC1_17a
By: reduce succession
P [204] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (stop_button_pressed@u and (exists v~Item that
                                  v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [1064] accept AadlEvent via stop_button_pressed
Q [1065] << stop_button_pressed@now >>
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
P [1065] << stop_button_pressed@now >>
S [1066] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Ended)
Q [1068] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Ended >>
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
P [1068] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Ended >>
S [1069] send log_event.itm via log_event
Q [205] << true >>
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
P [1074] << true >>
S [1078] assign display_message.itm.value := iPCA_Types::Message::Remove_Needle_Then_Press_Stop
Q [1079] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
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
P [1079] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
S [1080] send display_message.itm via display_message
Q [1081] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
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
P [1081] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
S [1082] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [1083] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [1083] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [1084] send sound_type.itm via sound_type
Q [206] << true >>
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
P [1089] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_17_remove_needle) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1094] accept AadlEvent via stop_button_pressed
Q [1095] << stop_button_pressed@now >>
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
P [1095] << stop_button_pressed@now >>
S [1096] assign display_message.itm.value :=
           iPCA_Types::Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush
Q [1098] << I[[display_message::itm::value,now]] =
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
P [1098] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
S [1099] send display_message.itm via display_message
Q [1100] << I[[display_message::itm::value,now]] =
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
P [1100] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
S [1101] assign vial_loaded.itm.value := false
Q [1102] << I[[vial_loaded::itm::value,now]] = false >>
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
P [1102] << I[[vial_loaded::itm::value,now]] = false >>
S [1103] send vial_loaded.itm via vial_loaded
Q [1104] << I[[vial_loaded::itm::value,now]] = false >>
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
P [1104] << I[[vial_loaded::itm::value,now]] = false >>
S [1105] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Needle_Removed)
Q [1107] << I[[log_event::itm::value::what,now]] = LoggedEvent::Needle_Removed >>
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
P [1107] << I[[log_event::itm::value::what,now]] = LoggedEvent::Needle_Removed >>
S [1108] send log_event.itm via log_event
Q [207] << true >>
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
P [1113] << (flush_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[flush_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_2_display_replace_vial) ., now are
                   not (flush_button_pressed@u and (exists v~Item that
                         v in I[[flush_button_pressed::incomingBuffer::elements,u]]))) >>
S [1118] accept AadlEvent via flush_button_pressed
Q [1119] << flush_button_pressed@now >>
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
P [1119] << flush_button_pressed@now >>
S [1120] assign display_message.itm.value :=
           iPCA_Types::Message::Flushing_Press_Stop_To_End
Q [1122] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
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
P [1122] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1123] send display_message.itm via display_message
Q [1124] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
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
P [1124] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1125] send new AadlEvent() via begin_flushing
Q [1126] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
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
P [1126] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1127] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Flushing_Started)
Q [1129] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Started >>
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
P [1129] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Started >>
S [1130] send log_event.itm via log_event
Q [208] << true >>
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
P [1135] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_5_flushing) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1140] accept AadlEvent via stop_button_pressed
Q [1141] << stop_button_pressed@now >>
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
P [1141] << stop_button_pressed@now >>
S [1142] assign display_message.itm.value :=
           iPCA_Types::Message::Remove_Flushing_Liquid_Then_Press_Stop
Q [1144] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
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
P [1144] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1145] send display_message.itm via display_message
Q [1146] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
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
P [1146] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1147] send new AadlEvent() via end_flushing
Q [1148] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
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
P [1148] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1149] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Flushing_Stopped)
Q [1151] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Stopped >>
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
P [1151] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Stopped >>
S [1152] send log_event.itm via log_event
Q [209] << true >>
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
P [1157] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_18_display_remove_vial) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1162] accept AadlEvent via stop_button_pressed
Q [1163] << stop_button_pressed@now >>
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
P [1163] << stop_button_pressed@now >>
S [1164] assign display_message.itm.value := iPCA_Types::Message::turn_off
Q [1165] << I[[display_message::itm::value,now]] = Message::turn_off >>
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
P [1165] << I[[display_message::itm::value,now]] = Message::turn_off >>
S [1166] send display_message.itm via display_message
Q [1167] << I[[display_message::itm::value,now]] = Message::turn_off >>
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
P [1167] << I[[display_message::itm::value,now]] = Message::turn_off >>
S [1168] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Vial_Removed)
Q [1170] << I[[log_event::itm::value::what,now]] = LoggedEvent::Vial_Removed >>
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
P [1170] << I[[log_event::itm::value::what,now]] = LoggedEvent::Vial_Removed >>
S [1171] send log_event.itm via log_event
Q [210] << true >>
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
P [1176] << (turn_off@now and (exists v~Item that
                                 v in I[[turn_off::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_19_display_turn_off_pump) ., now are
                   not (turn_off@u and (exists v~Item that
                                          v in I[[turn_off::incomingBuffer::elements,u]]))) >>
S [1181] accept AadlEvent via turn_off
Q [1182] << turn_off@now >>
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
P [1182] << turn_off@now >>
S [1183] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Turned_Off)
Q [1185] << I[[log_event::itm::value::what,now]] = LoggedEvent::Turned_Off >>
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
P [1185] << I[[log_event::itm::value::what,now]] = LoggedEvent::Turned_Off >>
S [1186] send log_event.itm via log_event
Q [211] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_19a.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end BT_1.Boss_Thread.i
