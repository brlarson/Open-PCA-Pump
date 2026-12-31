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
P [246] << true >>
S [250] assign display_message.itm.value := iPCA_Types::Message::No_Message
Q [251] << I[[display_message::itm::value,now]] = Message::No_Message >>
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
P [251] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [252] send display_message.itm via display_message
Q [253] << I[[display_message::itm::value,now]] = Message::No_Message >>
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
P [253] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [254] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [255] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [255] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [256] send sound_type.itm via sound_type
Q [257] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [257] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [258] assign vial_loaded.itm.value := false
Q [259] << I[[vial_loaded::itm::value,now]] = false >>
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
P [259] << I[[vial_loaded::itm::value,now]] = false >>
S [260] send vial_loaded.itm via vial_loaded
Q [261] << I[[vial_loaded::itm::value,now]] = false >>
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
P [261] << I[[vial_loaded::itm::value,now]] = false >>
S [262] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Power_On)
Q [264] << I[[log_event::itm::value::what,now]] = LoggedEvent::Power_On >>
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
P [264] << I[[log_event::itm::value::what,now]] = LoggedEvent::Power_On >>
S [265] send log_event.itm via log_event
Q [194] << true >>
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
P [270] << (post_fail@now and (exists v~Item that
                                 v in I[[post_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [275] accept AadlEvent via post_fail
Q [276] << post_fail@now >>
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
P [276] << post_fail@now >>
S [277] assign display_message.itm.value := iPCA_Types::Message::POST_failure
Q [278] << I[[display_message::itm::value,now]] = Message::POST_failure >>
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
P [278] << I[[display_message::itm::value,now]] = Message::POST_failure >>
S [279] send display_message.itm via display_message
Q [280] << I[[display_message::itm::value,now]] = Message::POST_failure >>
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
P [280] << I[[display_message::itm::value,now]] = Message::POST_failure >>
S [281] assign sound_type.itm.value := iPCA_Types::PcaSound::Beep
Q [282] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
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
P [282] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [283] send sound_type.itm via sound_type
Q [284] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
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
P [284] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [285] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::POST_Failed)
Q [287] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Failed >>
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
P [287] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Failed >>
S [288] send log_event.itm via log_event
Q [195] << true >>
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
P [293] << TimedOut({post_fail},2.0,now)
           and (forall u~Instant in birth(EC4_POST_fail) ., now are
                  not TimedOut({post_fail},2.0,u)) >>
S [298] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [299] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [299] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [300] send sound_type.itm via sound_type
Q [301] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [301] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [302] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [304] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [304] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [305] send log_event.itm via log_event
Q [236] << true >>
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
P [310] << (post_done@now and (exists v~Item that
                                 v in I[[post_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [315] accept AadlEvent via post_done
Q [316] << post_done@now >>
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
P [316] << post_done@now >>
S [317] assign display_message.itm.value := iPCA_Types::Message::If_Beep_Press_Stop_Button
Q [318] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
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
P [318] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
S [319] send display_message.itm via display_message
Q [320] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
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
P [320] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
S [321] assign sound_type.itm.value := iPCA_Types::PcaSound::Beep
Q [322] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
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
P [322] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [323] send sound_type.itm via sound_type
Q [324] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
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
P [324] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [325] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::POST_Passed)
Q [327] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Passed >>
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
P [327] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Passed >>
S [328] send log_event.itm via log_event
Q [196] << true >>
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
P [333] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [338] accept AadlEvent via stop_button_pressed
Q [339] << stop_button_pressed@now >>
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
P [339] << stop_button_pressed@now >>
S [340] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Audio_Confirmed)
Q [342] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Confirmed >>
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
P [342] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Confirmed >>
S [343] send log_event.itm via log_event
Q [198] << true >>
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
P [348] << TimedOut({post_done},10.0,now)
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [353] assign display_message.itm.value := iPCA_Types::Message::Sound_Failure
Q [354] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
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
P [354] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
S [355] send display_message.itm via display_message
Q [356] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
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
P [356] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
S [357] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [358] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [358] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [359] send sound_type.itm via sound_type
Q [360] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [360] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [361] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Audio_Not_Confirmed)
Q [363] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Not_Confirmed >>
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
P [363] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Not_Confirmed >>
S [364] send log_event.itm via log_event
Q [197] << true >>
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
P [369] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [374] accept AadlEvent via stop_button_pressed
Q [375] << stop_button_pressed@now >>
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
P [375] << stop_button_pressed@now >>
S [376] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [378] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [378] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [379] send log_event.itm via log_event
Q [236] << true >>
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
P [384] << TimedOut({post_done},15.0,now)
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [389] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [391] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [391] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [392] send log_event.itm via log_event
Q [236] << true >>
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
P [397] << true >>
S [401] assign display_message.itm.value := iPCA_Types::Message::Scan_Badge
Q [402] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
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
P [402] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [403] send display_message.itm via display_message
Q [404] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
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
P [404] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [405] send new AadlEvent() via do_scan
Q [199] << true >>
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
P [410] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_3_do_scan) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({do_scan},60.0,u))) >>
S [415] accept AadlEvent via scan_done
Q [416] << scan_done@now >>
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
P [416] << scan_done@now >>
S [417] send new AadlEvent() via authenticate_clinician
Q [418] << scan_done@now >>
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
P [418] << scan_done@now >>
S [419] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Badge_Scanned)
Q [421] << I[[log_event::itm::value::what,now]] = LoggedEvent::Badge_Scanned >>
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
P [421] << I[[log_event::itm::value::what,now]] = LoggedEvent::Badge_Scanned >>
S [422] send log_event.itm via log_event
Q [200] << true >>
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
P [427] << TimedOut({do_scan},60.0,now)
           and (forall u~Instant in birth(UC1_3_do_scan) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({do_scan},60.0,u))) >>
S [432] assign display_message.itm.value := iPCA_Types::Message::Scan_Badge_Or_Check_Scanner
Q [433] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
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
P [433] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
S [435] send display_message.itm via display_message
Q [436] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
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
P [436] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
S [438] send new AadlEvent() via do_scan
Q [199] << true >>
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
P [443] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [448] accept AadlEvent via authentication_pass
Q [449] << authentication_pass@now >>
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
P [449] << authentication_pass@now >>
S [450] assign display_message.itm.value := iPCA_Types::Message::Scan_Wristband
Q [451] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [451] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [452] send display_message.itm via display_message
Q [453] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [453] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [454] send new AadlEvent() via do_scan
Q [455] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [455] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [456] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Authenticated)
Q [458] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Authenticated >>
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
P [458] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Authenticated >>
S [459] send log_event.itm via log_event
Q [202] << true >>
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
P [464] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [469] accept AadlEvent via authentication_fail
Q [470] << authentication_fail@now >>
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
P [470] << authentication_fail@now >>
S [471] assign display_message.itm.value := iPCA_Types::Message::Clinician_Not_Authenticated
Q [472] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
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
P [472] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
S [473] send display_message.itm via display_message
Q [474] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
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
P [474] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
S [475] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Not_Authenticated)
Q [477] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Not_Authenticated >>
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
P [477] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Not_Authenticated >>
S [478] send log_event.itm via log_event
Q [201] << true >>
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
P [483] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [488] accept AadlEvent via stop_button_pressed
Q [489] << stop_button_pressed@now >>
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
P [489] << stop_button_pressed@now >>
S [490] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [492] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [492] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [493] send log_event.itm via log_event
Q [236] << true >>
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
P [498] << TimedOut({authenticate_clinician},90.0,now)
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [503] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [505] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [505] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [506] send log_event.itm via log_event
Q [236] << true >>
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
P [511] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({display_message},180.0,u))) >>
S [516] accept AadlEvent via scan_done
Q [517] << scan_done@now >>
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
P [517] << scan_done@now >>
S [518] send new AadlEvent() via authenticate_patient
Q [519] << scan_done@now >>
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
P [519] << scan_done@now >>
S [520] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Wristband_Scanned)
Q [522] << I[[log_event::itm::value::what,now]] = LoggedEvent::Wristband_Scanned >>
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
P [522] << I[[log_event::itm::value::what,now]] = LoggedEvent::Wristband_Scanned >>
S [523] send log_event.itm via log_event
Q [203] << true >>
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
P [528] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [533] accept AadlEvent via authentication_pass
Q [534] << authentication_pass@now >>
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
P [534] << authentication_pass@now >>
S [535] assign display_message.itm.value := iPCA_Types::Message::Scan_Rx
Q [536] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [536] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [537] send display_message.itm via display_message
Q [538] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [538] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [539] send new AadlEvent() via do_scan
Q [540] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [540] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [541] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Patient_Authenticated)
Q [543] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Authenticated >>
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
P [543] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Authenticated >>
S [544] send log_event.itm via log_event
Q [205] << true >>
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
P [549] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [554] accept AadlEvent via authentication_fail
Q [555] << authentication_fail@now >>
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
P [555] << authentication_fail@now >>
S [556] assign display_message.itm.value := iPCA_Types::Message::Patient_Not_Authenticated
Q [557] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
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
P [557] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
S [558] send display_message.itm via display_message
Q [559] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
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
P [559] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
S [560] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Patient_Not_Authenticated)
Q [562] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Not_Authenticated >>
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
P [562] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Not_Authenticated >>
S [563] send log_event.itm via log_event
Q [204] << true >>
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
P [568] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [573] accept AadlEvent via stop_button_pressed
Q [574] << stop_button_pressed@now >>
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
P [574] << stop_button_pressed@now >>
S [575] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [577] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [577] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [578] send log_event.itm via log_event
Q [236] << true >>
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
P [583] << TimedOut({authenticate_patient},90.0,now)
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [588] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [590] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [590] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [591] send log_event.itm via log_event
Q [236] << true >>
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
P [596] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({display_message},180.0,u))) >>
S [601] accept AadlEvent via scan_done
Q [602] << scan_done@now >>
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
P [602] << scan_done@now >>
S [603] send new AadlEvent() via authenticate_prescription
Q [604] << scan_done@now >>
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
P [604] << scan_done@now >>
S [605] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Scanned)
Q [607] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Scanned >>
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
P [607] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Scanned >>
S [608] send log_event.itm via log_event
Q [206] << true >>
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
P [613] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [618] accept AadlEvent via authentication_pass
Q [619] << authentication_pass@now >>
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
P [619] << authentication_pass@now >>
S [620] send new AadlEvent() via check_prescription
Q [621] << authentication_pass@now >>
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
P [621] << authentication_pass@now >>
S [622] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Authenticated)
Q [624] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Authenticated >>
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
P [624] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Authenticated >>
S [625] send log_event.itm via log_event
Q [208] << true >>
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
P [630] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [635] accept AadlEvent via authentication_fail
Q [636] << authentication_fail@now >>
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
P [636] << authentication_fail@now >>
S [637] assign display_message.itm.value := iPCA_Types::Message::Prescription_Not_Authenticated
Q [638] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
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
P [638] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
S [639] send display_message.itm via display_message
Q [640] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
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
P [640] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
S [641] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Not_Authenticated)
Q [643] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Not_Authenticated >>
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
P [643] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Not_Authenticated >>
S [644] send log_event.itm via log_event
Q [207] << true >>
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
P [649] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [654] accept AadlEvent via stop_button_pressed
Q [655] << stop_button_pressed@now >>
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
P [655] << stop_button_pressed@now >>
S [656] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [658] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [658] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [659] send log_event.itm via log_event
Q [236] << true >>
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
P [664] << TimedOut({authenticate_prescription},90.0,now)
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [669] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [671] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [671] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [672] send log_event.itm via log_event
Q [236] << true >>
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
P [677] << (drug_not_in_library@now and (exists v~Item that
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
S [682] accept AadlEvent via drug_not_in_library
Q [683] << drug_not_in_library@now >>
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
P [683] << drug_not_in_library@now >>
S [684] assign display_message.itm.value := iPCA_Types::Message::drug_not_in_library
Q [685] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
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
P [685] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
S [686] send display_message.itm via display_message
Q [687] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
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
P [687] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
S [688] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Drug_Not_In_Library)
Q [690] << I[[log_event::itm::value::what,now]] = LoggedEvent::Drug_Not_In_Library >>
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
P [690] << I[[log_event::itm::value::what,now]] = LoggedEvent::Drug_Not_In_Library >>
S [691] send log_event.itm via log_event
Q [209] << true >>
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
P [696] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [701] accept AadlEvent via stop_button_pressed
Q [702] << stop_button_pressed@now >>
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
P [702] << stop_button_pressed@now >>
S [703] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [705] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [705] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [706] send log_event.itm via log_event
Q [236] << true >>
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
P [711] << TimedOut({check_prescription},90.0,now)
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [716] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [718] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [718] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [719] send log_event.itm via log_event
Q [236] << true >>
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
P [724] << (hard_limit_violated@now and (exists v~Item that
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
S [729] accept AadlEvent via hard_limit_violated
Q [730] << hard_limit_violated@now >>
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
P [730] << hard_limit_violated@now >>
S [731] assign display_message.itm.value := iPCA_Types::Message::hard_limit_violated
Q [732] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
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
P [732] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
S [733] send display_message.itm via display_message
Q [734] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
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
P [734] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
S [735] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Hard_Limit_Violated)
Q [737] << I[[log_event::itm::value::what,now]] = LoggedEvent::Hard_Limit_Violated >>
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
P [737] << I[[log_event::itm::value::what,now]] = LoggedEvent::Hard_Limit_Violated >>
S [738] send log_event.itm via log_event
Q [210] << true >>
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
P [743] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [748] accept AadlEvent via stop_button_pressed
Q [749] << stop_button_pressed@now >>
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
P [749] << stop_button_pressed@now >>
S [750] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [752] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [752] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [753] send log_event.itm via log_event
Q [236] << true >>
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
P [758] << TimedOut({hard_limit_violated},90.0,now)
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [763] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [765] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [765] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [766] send log_event.itm via log_event
Q [236] << true >>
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
P [771] << (reject_soft_limit_exception@now and (exists v~Item that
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
S [776] accept AadlEvent via reject_soft_limit_exception
Q [777] << reject_soft_limit_exception@now >>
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
P [777] << reject_soft_limit_exception@now >>
S [778] assign display_message.itm.value := iPCA_Types::Message::Soft_Limit_Rejected
Q [779] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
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
P [779] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
S [780] send display_message.itm via display_message
Q [781] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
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
P [781] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
S [782] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Soft_Limit_Rejected)
Q [784] << I[[log_event::itm::value::what,now]] = LoggedEvent::Soft_Limit_Rejected >>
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
P [784] << I[[log_event::itm::value::what,now]] = LoggedEvent::Soft_Limit_Rejected >>
S [785] send log_event.itm via log_event
Q [211] << true >>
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
P [790] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [795] accept AadlEvent via stop_button_pressed
Q [796] << stop_button_pressed@now >>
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
P [796] << stop_button_pressed@now >>
S [797] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [799] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [799] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [800] send log_event.itm via log_event
Q [236] << true >>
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
P [805] << TimedOut({reject_soft_limit_exception},90.0,now)
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [810] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [812] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [812] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [813] send log_event.itm via log_event
Q [236] << true >>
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
P [818] << (prescription_okay@now and (exists v~Item that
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
S [823] accept AadlEvent via prescription_okay
Q [824] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [824] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [826] assign display_message.itm.value := iPCA_Types::Message::Insert_Vial_and_Close_Door
Q [827] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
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
P [827] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [829] send display_message.itm via display_message
Q [830] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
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
P [830] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [832] send new AadlEvent() via begin_infusion
Q [833] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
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
P [833] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [835] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Approved)
Q [837] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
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
P [837] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [839] send log_event.itm via log_event
Q [213] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [213] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (door_closed@now and (exists v~Item that
                                       v in I[[door_closed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are
                  not ((door_closed@u and (exists v~Item that
                                             v in I[[door_closed::incomingBuffer::elements,u]]))
                                                 or TimedOut({display_message},180.0,u))) >>
S [849] accept AadlEvent via door_closed
Q [850] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [850] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [852] assign display_message.itm.value := iPCA_Types::Message::Attach_Tube
Q [853] << I[[display_message::itm::value,now]] = Message::Attach_Tube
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
P [853] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [855] send display_message.itm via display_message
Q [856] << I[[display_message::itm::value,now]] = Message::Attach_Tube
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
P [856] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [858] assign vial_loaded.itm.value := true
Q [859] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [859] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [861] send vial_loaded.itm via vial_loaded
Q [862] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [862] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [864] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Door_Closed)
Q [866] << I[[log_event::itm::value::what,now]] = LoggedEvent::Door_Closed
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
P [866] << I[[log_event::itm::value::what,now]] = LoggedEvent::Door_Closed
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [868] send log_event.itm via log_event
Q [215] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [215] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({door_closed},20.0,now)
           and (forall u~Instant in birth(UC1_11_display_attach_tube) ., now are
                  not TimedOut({door_closed},20.0,u)) >>
S [878] assign display_message.itm.value := iPCA_Types::Message::Press_start_to_begin_priming
Q [879] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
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
P [879] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [881] send display_message.itm via display_message
Q [882] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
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
P [882] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [884] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Ready_To_Prime)
Q [886] << I[[log_event::itm::value::what,now]] = LoggedEvent::Ready_To_Prime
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
P [886] << I[[log_event::itm::value::what,now]] = LoggedEvent::Ready_To_Prime
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [888] send log_event.itm via log_event
Q [217] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [217] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [898] accept AadlEvent via start_button_pressed
Q [899] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [899] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [901] assign display_message.itm.value := iPCA_Types::Message::Press_stop_to_end_priming
Q [902] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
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
P [902] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [904] send display_message.itm via display_message
Q [905] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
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
P [905] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [907] send new AadlEvent() via begin_priming
Q [908] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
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
P [908] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [910] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Started)
Q [912] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Started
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
P [912] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Started
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [914] send log_event.itm via log_event
Q [219] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [219] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [924] accept AadlEvent via stop_button_pressed
Q [925] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [925] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [927] assign display_message.itm.value := iPCA_Types::Message::Insert_Needle_Then_Press_Start
Q [928] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [928] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [930] send display_message.itm via display_message
Q [931] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [931] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [933] send new AadlEvent() via end_priming
Q [934] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [934] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [936] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Stopped)
Q [938] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Stopped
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
P [938] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Stopped
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [940] send log_event.itm via log_event
Q [222] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [219] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({begin_priming},6.0,now)
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [950] assign display_message.itm.value := iPCA_Types::Message::Priming_Failure
Q [951] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [951] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [952] send display_message.itm via display_message
Q [953] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [953] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [954] send new AadlEvent() via end_priming
Q [955] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [955] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [956] send new AadlEvent() via priming_failure
Q [957] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [957] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [958] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Failed)
Q [960] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Failed >>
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
P [960] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Failed >>
S [961] send log_event.itm via log_event
Q [220] << true >>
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
P [966] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},90.0,u))) >>
S [971] accept AadlEvent via stop_button_pressed
Q [972] << stop_button_pressed@now >>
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
P [972] << stop_button_pressed@now >>
S [973] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [975] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [975] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [976] send log_event.itm via log_event
Q [236] << true >>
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
P [981] << TimedOut({begin_priming},90.0,now)
           and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},90.0,u))) >>
S [986] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [988] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [988] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [989] send log_event.itm via log_event
Q [236] << true >>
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
P [222] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [999] accept AadlEvent via start_button_pressed
Q [1000] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1000] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1002] send new AadlEvent() via begin_infusion
Q [1003] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1003] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1005] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Started)
Q [1007] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started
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
P [1007] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1009] send log_event.itm via log_event
Q [233] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1014] << TimedOut({display_message},180.0,now)
            and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({display_message},180.0,u))) >>
S [1019] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)
Q [1021] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1021] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1023] send log_event.itm via log_event
Q [1024] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1024] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1026] send new AadlEvent() via long_pause
Q [223] << true >>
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
P [1031] << (authentication_pass@now and (exists v~Item that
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
S [1036] accept AadlEvent via authentication_pass
Q [1037] << authentication_pass@now >>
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
P [1037] << authentication_pass@now >>
S [1038] assign display_message.itm.value := iPCA_Types::Message::Scan_Wristband
Q [1039] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [1039] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [1040] send display_message.itm via display_message
Q [1041] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [1041] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [1042] send new AadlEvent() via do_scan
Q [1043] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [1043] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [1044] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)
Q [1046] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>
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
P [1046] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>
S [1047] send log_event.itm via log_event
Q [202] << true >>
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
P [1052] << (scan_done@now and (exists v~Item that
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
S [1057] accept AadlEvent via scan_done
Q [223] << true >>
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
P [1062] << (authentication_fail@now and (exists v~Item that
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
S [1067] accept AadlEvent via authentication_fail
Q [223] << true >>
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
P [1072] << TimedOut({display_message},180.0,now)
            and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({display_message},180.0,u))) >>
S [1077] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)
Q [1079] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1079] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1081] send log_event.itm via log_event
Q [1082] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1082] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1084] send new AadlEvent() via long_pause
Q [224] << true >>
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
P [1089] << (authentication_pass@now and (exists v~Item that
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
S [1094] accept AadlEvent via authentication_pass
Q [1095] << authentication_pass@now >>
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
P [1095] << authentication_pass@now >>
S [1096] assign display_message.itm.value := iPCA_Types::Message::Scan_Rx
Q [1097] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [1097] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [1098] send display_message.itm via display_message
Q [1099] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [1099] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [1100] send new AadlEvent() via do_scan
Q [1101] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [1101] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [1102] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)
Q [1104] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>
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
P [1104] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>
S [1105] send log_event.itm via log_event
Q [205] << true >>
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
P [1110] << (scan_done@now and (exists v~Item that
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
S [1115] accept AadlEvent via scan_done
Q [224] << true >>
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
P [1120] << (authentication_fail@now and (exists v~Item that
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
S [1125] accept AadlEvent via authentication_fail
Q [224] << true >>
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
P [1130] << TimedOut({check_prescription},180.0,now)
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
S [1135] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)
Q [1137] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1137] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1139] send log_event.itm via log_event
Q [1140] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1140] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1142] send new AadlEvent() via long_pause
Q [225] << true >>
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
P [1147] << (authentication_pass@now and (exists v~Item that
                                            v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_check) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (prescription_okay@u and (exists v~Item that
                                   v in I[[prescription_okay::incomingBuffer::elements,u]])))) >>
S [1152] accept AadlEvent via authentication_pass
Q [1153] << authentication_pass@now >>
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
P [1153] << authentication_pass@now >>
S [1154] send new AadlEvent() via check_prescription
Q [1155] << authentication_pass@now >>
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
P [1155] << authentication_pass@now >>
S [1156] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)
Q [1158] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>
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
P [1158] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>
S [1159] send log_event.itm via log_event
Q [208] << true >>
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
P [213] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are
                  not ((door_closed@u and (exists v~Item that
                                             v in I[[door_closed::incomingBuffer::elements,u]]))
                                                 or TimedOut({display_message},180.0,u))) >>
S [1169] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)
Q [1171] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1171] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1174] send log_event.itm via log_event
Q [1175] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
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
P [1175] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1177] send new AadlEvent() via long_pause
Q [227] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [227] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_vial) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (door_closed@u and (exists v~Item that
                                  v in I[[door_closed::incomingBuffer::elements,u]])))) >>
S [1187] accept AadlEvent via authentication_pass
Q [1188] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1188] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1190] assign display_message.itm.value := iPCA_Types::Message::Insert_Vial_and_Close_Door
Q [1191] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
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
P [1191] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1193] send display_message.itm via display_message
Q [1194] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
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
P [1194] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1196] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)
Q [1198] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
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
P [1198] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1200] send log_event.itm via log_event
Q [213] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [227] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (door_closed@now and (exists v~Item that
                                       v in I[[door_closed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_vial) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (door_closed@u and (exists v~Item that
                                  v in I[[door_closed::incomingBuffer::elements,u]])))) >>
S [1210] accept AadlEvent via door_closed
Q [1211] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1211] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1213] ->
Q [227] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [217] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [1222] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)
Q [1224] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1224] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1227] send log_event.itm via log_event
Q [1228] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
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
P [1228] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1230] send new AadlEvent() via long_pause
Q [229] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [229] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_prime) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1240] accept AadlEvent via authentication_pass
Q [1241] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1241] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1243] assign display_message.itm.value := iPCA_Types::Message::Press_start_to_begin_priming
Q [1244] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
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
P [1244] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1246] send display_message.itm via display_message
Q [1247] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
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
P [1247] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1249] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)
Q [1251] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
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
P [1251] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1253] send log_event.itm via log_event
Q [217] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [229] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_prime) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1263] accept AadlEvent via start_button_pressed
Q [1264] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1264] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1266] ->
Q [229] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [222] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [1275] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)
Q [1277] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1277] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1280] send log_event.itm via log_event
Q [1281] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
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
P [1281] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1283] send new AadlEvent() via long_pause
Q [231] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [231] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_needle) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1293] accept AadlEvent via authentication_pass
Q [1294] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1294] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1296] assign display_message.itm.value := iPCA_Types::Message::Insert_Needle_Then_Press_Start
Q [1297] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [1297] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1299] send display_message.itm via display_message
Q [1300] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [1300] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1302] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)
Q [1304] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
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
P [1304] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1306] send log_event.itm via log_event
Q [222] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [231] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_needle) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1316] accept AadlEvent via start_button_pressed
Q [1317] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1317] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1319] ->
Q [231] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1323] << (prescription_okay@now and (exists v~Item that
                                          v in
                                              I[[prescription_okay::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_check) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (prescription_okay@u and (exists v~Item that
                                   v in I[[prescription_okay::incomingBuffer::elements,u]])))) >>
S [1328] accept AadlEvent via prescription_okay
Q [1329] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1329] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1331] send new AadlEvent() via begin_infusion
Q [1332] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1332] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1334] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Approved)
Q [1336] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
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
P [1336] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1338] send log_event.itm via log_event
Q [227] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [233] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1348] accept AadlEvent via stop_button_pressed
Q [1349] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1349] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1351] send new AadlEvent() via halt_infusion
Q [1352] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1352] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1354] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Stopped)
Q [1356] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped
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
P [1356] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1358] send log_event.itm via log_event
Q [235] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [235] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (stop_button_pressed@u and (exists v~Item that
                                  v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [1368] accept AadlEvent via start_button_pressed
Q [1369] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1369] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1371] send new AadlEvent() via begin_infusion
Q [1372] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1372] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1374] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Resumed)
Q [1376] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Resumed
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
P [1376] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Resumed
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1378] send log_event.itm via log_event
Q [233] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [233] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1388] accept AadlEvent via start_button_pressed
Q [1389] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1389] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1391] send new AadlEvent() via begin_infusion
Q [1392] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1392] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1394] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Start_Pressed)
Q [1396] << I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed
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
P [1396] << I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1398] send log_event.itm via log_event
Q [233] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [233] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1408] accept AadlEvent via low_reservoir
Q [1409] << low_reservoir@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1409] << low_reservoir@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1411] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Low)
Q [1413] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low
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
P [1413] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1415] send log_event.itm via log_event
Q [233] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [233] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1425] accept AadlEvent via empty_reservoir
Q [1426] << empty_reservoir@now >>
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
P [1426] << empty_reservoir@now >>
S [1427] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty)
Q [1429] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>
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
P [1429] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>
S [1430] send log_event.itm via log_event
Q [236] << true >>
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
P [235] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (stop_button_pressed@u and (exists v~Item that
                                  v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [1440] accept AadlEvent via stop_button_pressed
Q [1441] << stop_button_pressed@now >>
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
P [1441] << stop_button_pressed@now >>
S [1442] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Ended)
Q [1444] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Ended >>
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
P [1444] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Ended >>
S [1445] send log_event.itm via log_event
Q [236] << true >>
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
P [1450] << true >>
S [1454] assign display_message.itm.value := iPCA_Types::Message::Remove_Needle_Then_Press_Stop
Q [1455] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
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
P [1455] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
S [1456] send display_message.itm via display_message
Q [1457] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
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
P [1457] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
S [1458] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [1459] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [1459] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [1460] send sound_type.itm via sound_type
Q [237] << true >>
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
P [1465] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_17_remove_needle) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1470] accept AadlEvent via stop_button_pressed
Q [1471] << stop_button_pressed@now >>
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
P [1471] << stop_button_pressed@now >>
S [1472] assign display_message.itm.value :=
           iPCA_Types::Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush
Q [1474] << I[[display_message::itm::value,now]] =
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
P [1474] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
S [1475] send display_message.itm via display_message
Q [1476] << I[[display_message::itm::value,now]] =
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
P [1476] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
S [1477] assign vial_loaded.itm.value := false
Q [1478] << I[[vial_loaded::itm::value,now]] = false >>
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
P [1478] << I[[vial_loaded::itm::value,now]] = false >>
S [1479] send vial_loaded.itm via vial_loaded
Q [1480] << I[[vial_loaded::itm::value,now]] = false >>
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
P [1480] << I[[vial_loaded::itm::value,now]] = false >>
S [1481] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Needle_Removed)
Q [1483] << I[[log_event::itm::value::what,now]] = LoggedEvent::Needle_Removed >>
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
P [1483] << I[[log_event::itm::value::what,now]] = LoggedEvent::Needle_Removed >>
S [1484] send log_event.itm via log_event
Q [238] << true >>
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
P [1489] << (flush_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[flush_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_2_display_replace_vial) ., now are
                   not (flush_button_pressed@u and (exists v~Item that
                         v in I[[flush_button_pressed::incomingBuffer::elements,u]]))) >>
S [1494] accept AadlEvent via flush_button_pressed
Q [1495] << flush_button_pressed@now >>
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
P [1495] << flush_button_pressed@now >>
S [1496] assign display_message.itm.value :=
           iPCA_Types::Message::Flushing_Press_Stop_To_End
Q [1498] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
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
P [1498] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1499] send display_message.itm via display_message
Q [1500] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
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
P [1500] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1501] send new AadlEvent() via begin_flushing
Q [1502] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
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
P [1502] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1503] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Flushing_Started)
Q [1505] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Started >>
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
P [1505] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Started >>
S [1506] send log_event.itm via log_event
Q [239] << true >>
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
P [1511] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_5_flushing) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1516] accept AadlEvent via stop_button_pressed
Q [1517] << stop_button_pressed@now >>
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
P [1517] << stop_button_pressed@now >>
S [1518] assign display_message.itm.value :=
           iPCA_Types::Message::Remove_Flushing_Liquid_Then_Press_Stop
Q [1520] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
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
P [1520] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1521] send display_message.itm via display_message
Q [1522] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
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
P [1522] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1523] send new AadlEvent() via end_flushing
Q [1524] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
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
P [1524] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1525] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Flushing_Stopped)
Q [1527] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Stopped >>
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
P [1527] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Stopped >>
S [1528] send log_event.itm via log_event
Q [240] << true >>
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
P [1533] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_18_display_remove_vial) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1538] accept AadlEvent via stop_button_pressed
Q [1539] << stop_button_pressed@now >>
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
P [1539] << stop_button_pressed@now >>
S [1540] assign display_message.itm.value := iPCA_Types::Message::turn_off
Q [1541] << I[[display_message::itm::value,now]] = Message::turn_off >>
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
P [1541] << I[[display_message::itm::value,now]] = Message::turn_off >>
S [1542] send display_message.itm via display_message
Q [1543] << I[[display_message::itm::value,now]] = Message::turn_off >>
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
P [1543] << I[[display_message::itm::value,now]] = Message::turn_off >>
S [1544] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Vial_Removed)
Q [1546] << I[[log_event::itm::value::what,now]] = LoggedEvent::Vial_Removed >>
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
P [1546] << I[[log_event::itm::value::what,now]] = LoggedEvent::Vial_Removed >>
S [1547] send log_event.itm via log_event
Q [241] << true >>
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
P [1552] << (turn_off@now and (exists v~Item that
                                 v in I[[turn_off::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_19_display_turn_off_pump) ., now are
                   not (turn_off@u and (exists v~Item that
                                          v in I[[turn_off::incomingBuffer::elements,u]]))) >>
S [1557] accept AadlEvent via turn_off
Q [1558] << turn_off@now >>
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
P [1558] << turn_off@now >>
S [1559] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Turned_Off)
Q [1561] << I[[log_event::itm::value::what,now]] = LoggedEvent::Turned_Off >>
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
P [1561] << I[[log_event::itm::value::what,now]] = LoggedEvent::Turned_Off >>
S [1562] send log_event.itm via log_event
Q [242] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_19a.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end BT_1.Boss_Thread.i
