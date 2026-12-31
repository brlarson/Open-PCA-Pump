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
P [245] << true >>
S [249] assign display_message.itm.value := iPCA_Types::Message::No_Message
Q [250] << I[[display_message::itm::value,now]] = Message::No_Message >>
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
P [250] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [251] send display_message.itm via display_message
Q [252] << I[[display_message::itm::value,now]] = Message::No_Message >>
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
P [252] << I[[display_message::itm::value,now]] = Message::No_Message >>
S [253] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [254] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [254] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [255] send sound_type.itm via sound_type
Q [256] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [256] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [257] assign vial_loaded.itm.value := false
Q [258] << I[[vial_loaded::itm::value,now]] = false >>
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
P [258] << I[[vial_loaded::itm::value,now]] = false >>
S [259] send vial_loaded.itm via vial_loaded
Q [260] << I[[vial_loaded::itm::value,now]] = false >>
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
P [260] << I[[vial_loaded::itm::value,now]] = false >>
S [261] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Power_On)
Q [263] << I[[log_event::itm::value::what,now]] = LoggedEvent::Power_On >>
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
P [263] << I[[log_event::itm::value::what,now]] = LoggedEvent::Power_On >>
S [264] send log_event.itm via log_event
Q [193] << true >>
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
P [269] << (post_fail@now and (exists v~Item that
                                 v in I[[post_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [274] accept AadlEvent via post_fail
Q [275] << post_fail@now >>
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
P [275] << post_fail@now >>
S [276] assign display_message.itm.value := iPCA_Types::Message::POST_failure
Q [277] << I[[display_message::itm::value,now]] = Message::POST_failure >>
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
P [277] << I[[display_message::itm::value,now]] = Message::POST_failure >>
S [278] send display_message.itm via display_message
Q [279] << I[[display_message::itm::value,now]] = Message::POST_failure >>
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
P [279] << I[[display_message::itm::value,now]] = Message::POST_failure >>
S [280] assign sound_type.itm.value := iPCA_Types::PcaSound::Beep
Q [281] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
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
P [281] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [282] send sound_type.itm via sound_type
Q [283] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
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
P [283] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [284] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::POST_Failed)
Q [286] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Failed >>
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
P [286] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Failed >>
S [287] send log_event.itm via log_event
Q [194] << true >>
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
P [292] << TimedOut({post_fail},2.0,now)
           and (forall u~Instant in birth(EC4_POST_fail) ., now are
                  not TimedOut({post_fail},2.0,u)) >>
S [297] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [298] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [298] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [299] send sound_type.itm via sound_type
Q [300] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [300] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [301] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [303] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [303] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [304] send log_event.itm via log_event
Q [235] << true >>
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
P [309] << (post_done@now and (exists v~Item that
                                 v in I[[post_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC4_POST) ., now are
                  not ((post_fail@u and (exists v~Item that
                                           v in I[[post_fail::incomingBuffer::elements,u]]))
                                               or (post_done@u and (exists v~Item that
                                                     v in
                                                      I[[post_done::incomingBuffer::elements,u]]))))
                                                         >>
S [314] accept AadlEvent via post_done
Q [315] << post_done@now >>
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
P [315] << post_done@now >>
S [316] assign display_message.itm.value := iPCA_Types::Message::If_Beep_Press_Stop_Button
Q [317] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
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
P [317] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
S [318] send display_message.itm via display_message
Q [319] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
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
P [319] << I[[display_message::itm::value,now]] = Message::If_Beep_Press_Stop_Button >>
S [320] assign sound_type.itm.value := iPCA_Types::PcaSound::Beep
Q [321] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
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
P [321] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [322] send sound_type.itm via sound_type
Q [323] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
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
P [323] << I[[sound_type::itm::value,now]] = PcaSound::Beep >>
S [324] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::POST_Passed)
Q [326] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Passed >>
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
P [326] << I[[log_event::itm::value::what,now]] = LoggedEvent::POST_Passed >>
S [327] send log_event.itm via log_event
Q [195] << true >>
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
P [332] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [337] accept AadlEvent via stop_button_pressed
Q [338] << stop_button_pressed@now >>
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
P [338] << stop_button_pressed@now >>
S [339] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Audio_Confirmed)
Q [341] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Confirmed >>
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
P [341] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Confirmed >>
S [342] send log_event.itm via log_event
Q [197] << true >>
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
P [347] << TimedOut({post_done},10.0,now)
           and (forall u~Instant in birth(UC1_2_make_sound) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},10.0,u))) >>
S [352] assign display_message.itm.value := iPCA_Types::Message::Sound_Failure
Q [353] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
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
P [353] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
S [354] send display_message.itm via display_message
Q [355] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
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
P [355] << I[[display_message::itm::value,now]] = Message::Sound_Failure >>
S [356] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [357] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [357] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [358] send sound_type.itm via sound_type
Q [359] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [359] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [360] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Audio_Not_Confirmed)
Q [362] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Not_Confirmed >>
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
P [362] << I[[log_event::itm::value::what,now]] = LoggedEvent::Audio_Not_Confirmed >>
S [363] send log_event.itm via log_event
Q [196] << true >>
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
P [368] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [373] accept AadlEvent via stop_button_pressed
Q [374] << stop_button_pressed@now >>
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
P [374] << stop_button_pressed@now >>
S [375] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [377] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [377] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [378] send log_event.itm via log_event
Q [235] << true >>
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
P [383] << TimedOut({post_done},15.0,now)
           and (forall u~Instant in birth(EC17_audio_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({post_done},15.0,u))) >>
S [388] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [390] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [390] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [391] send log_event.itm via log_event
Q [235] << true >>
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
P [396] << true >>
S [400] assign display_message.itm.value := iPCA_Types::Message::Scan_Badge
Q [401] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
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
P [401] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [402] send display_message.itm via display_message
Q [403] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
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
P [403] << I[[display_message::itm::value,now]] = Message::Scan_Badge >>
S [404] send new AadlEvent() via do_scan
Q [198] << true >>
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
P [409] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_3_do_scan) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({do_scan},60.0,u))) >>
S [414] accept AadlEvent via scan_done
Q [415] << scan_done@now >>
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
P [415] << scan_done@now >>
S [416] send new AadlEvent() via authenticate_clinician
Q [417] << scan_done@now >>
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
P [417] << scan_done@now >>
S [418] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Badge_Scanned)
Q [420] << I[[log_event::itm::value::what,now]] = LoggedEvent::Badge_Scanned >>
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
P [420] << I[[log_event::itm::value::what,now]] = LoggedEvent::Badge_Scanned >>
S [421] send log_event.itm via log_event
Q [199] << true >>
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
P [426] << TimedOut({do_scan},60.0,now)
           and (forall u~Instant in birth(UC1_3_do_scan) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({do_scan},60.0,u))) >>
S [431] assign display_message.itm.value := iPCA_Types::Message::Scan_Badge_Or_Check_Scanner
Q [432] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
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
P [432] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
S [434] send display_message.itm via display_message
Q [435] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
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
P [435] << I[[display_message::itm::value,now]] = Message::Scan_Badge_Or_Check_Scanner >>
S [437] send new AadlEvent() via do_scan
Q [198] << true >>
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
P [442] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [447] accept AadlEvent via authentication_pass
Q [448] << authentication_pass@now >>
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
P [448] << authentication_pass@now >>
S [449] assign display_message.itm.value := iPCA_Types::Message::Scan_Wristband
Q [450] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [450] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [451] send display_message.itm via display_message
Q [452] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [452] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [453] send new AadlEvent() via do_scan
Q [454] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [454] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [455] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Authenticated)
Q [457] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Authenticated >>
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
P [457] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Authenticated >>
S [458] send log_event.itm via log_event
Q [201] << true >>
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
P [463] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_4_authenticate_clinician) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [468] accept AadlEvent via authentication_fail
Q [469] << authentication_fail@now >>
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
P [469] << authentication_fail@now >>
S [470] assign display_message.itm.value := iPCA_Types::Message::Clinician_Not_Authenticated
Q [471] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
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
P [471] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
S [472] send display_message.itm via display_message
Q [473] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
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
P [473] << I[[display_message::itm::value,now]] = Message::Clinician_Not_Authenticated >>
S [474] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Not_Authenticated)
Q [476] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Not_Authenticated >>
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
P [476] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Not_Authenticated >>
S [477] send log_event.itm via log_event
Q [200] << true >>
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
P [482] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [487] accept AadlEvent via stop_button_pressed
Q [488] << stop_button_pressed@now >>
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
P [488] << stop_button_pressed@now >>
S [489] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [491] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [491] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [492] send log_event.itm via log_event
Q [235] << true >>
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
P [497] << TimedOut({authenticate_clinician},90.0,now)
           and (forall u~Instant in birth(EC14_clinician_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_clinician},90.0,u))) >>
S [502] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [504] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [504] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [505] send log_event.itm via log_event
Q [235] << true >>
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
P [510] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({display_message},180.0,u))) >>
S [515] accept AadlEvent via scan_done
Q [516] << scan_done@now >>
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
P [516] << scan_done@now >>
S [517] send new AadlEvent() via authenticate_patient
Q [518] << scan_done@now >>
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
P [518] << scan_done@now >>
S [519] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Wristband_Scanned)
Q [521] << I[[log_event::itm::value::what,now]] = LoggedEvent::Wristband_Scanned >>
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
P [521] << I[[log_event::itm::value::what,now]] = LoggedEvent::Wristband_Scanned >>
S [522] send log_event.itm via log_event
Q [202] << true >>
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
P [527] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [532] accept AadlEvent via authentication_pass
Q [533] << authentication_pass@now >>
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
P [533] << authentication_pass@now >>
S [534] assign display_message.itm.value := iPCA_Types::Message::Scan_Rx
Q [535] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [535] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [536] send display_message.itm via display_message
Q [537] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [537] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [538] send new AadlEvent() via do_scan
Q [539] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [539] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [540] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Patient_Authenticated)
Q [542] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Authenticated >>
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
P [542] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Authenticated >>
S [543] send log_event.itm via log_event
Q [204] << true >>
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
P [548] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_6_authenticate_patient) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [553] accept AadlEvent via authentication_fail
Q [554] << authentication_fail@now >>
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
P [554] << authentication_fail@now >>
S [555] assign display_message.itm.value := iPCA_Types::Message::Patient_Not_Authenticated
Q [556] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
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
P [556] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
S [557] send display_message.itm via display_message
Q [558] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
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
P [558] << I[[display_message::itm::value,now]] = Message::Patient_Not_Authenticated >>
S [559] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Patient_Not_Authenticated)
Q [561] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Not_Authenticated >>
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
P [561] << I[[log_event::itm::value::what,now]] = LoggedEvent::Patient_Not_Authenticated >>
S [562] send log_event.itm via log_event
Q [203] << true >>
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
P [567] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [572] accept AadlEvent via stop_button_pressed
Q [573] << stop_button_pressed@now >>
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
P [573] << stop_button_pressed@now >>
S [574] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [576] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [576] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [577] send log_event.itm via log_event
Q [235] << true >>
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
P [582] << TimedOut({authenticate_patient},90.0,now)
           and (forall u~Instant in birth(EC15_patient_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_patient},90.0,u))) >>
S [587] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [589] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [589] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [590] send log_event.itm via log_event
Q [235] << true >>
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
P [595] << (scan_done@now and (exists v~Item that
                                 v in I[[scan_done::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are
                  not ((scan_done@u and (exists v~Item that
                                           v in I[[scan_done::incomingBuffer::elements,u]]))
                                               or TimedOut({display_message},180.0,u))) >>
S [600] accept AadlEvent via scan_done
Q [601] << scan_done@now >>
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
P [601] << scan_done@now >>
S [602] send new AadlEvent() via authenticate_prescription
Q [603] << scan_done@now >>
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
P [603] << scan_done@now >>
S [604] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Scanned)
Q [606] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Scanned >>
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
P [606] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Scanned >>
S [607] send log_event.itm via log_event
Q [205] << true >>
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
P [612] << (authentication_pass@now and (exists v~Item that
                                           v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [617] accept AadlEvent via authentication_pass
Q [618] << authentication_pass@now >>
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
P [618] << authentication_pass@now >>
S [619] send new AadlEvent() via check_prescription
Q [620] << authentication_pass@now >>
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
P [620] << authentication_pass@now >>
S [621] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Authenticated)
Q [623] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Authenticated >>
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
P [623] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Authenticated >>
S [624] send log_event.itm via log_event
Q [207] << true >>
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
P [629] << (authentication_fail@now and (exists v~Item that
                                           v in
                                            I[[authentication_fail::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_8_authenticate_Rx) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (authentication_fail@u and (exists v~Item that
                                  v in I[[authentication_fail::incomingBuffer::elements,u]])))) >>
S [634] accept AadlEvent via authentication_fail
Q [635] << authentication_fail@now >>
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
P [635] << authentication_fail@now >>
S [636] assign display_message.itm.value := iPCA_Types::Message::Prescription_Not_Authenticated
Q [637] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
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
P [637] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
S [638] send display_message.itm via display_message
Q [639] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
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
P [639] << I[[display_message::itm::value,now]] = Message::Prescription_Not_Authenticated >>
S [640] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Not_Authenticated)
Q [642] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Not_Authenticated >>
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
P [642] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Not_Authenticated >>
S [643] send log_event.itm via log_event
Q [206] << true >>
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
P [648] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [653] accept AadlEvent via stop_button_pressed
Q [654] << stop_button_pressed@now >>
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
P [654] << stop_button_pressed@now >>
S [655] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [657] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [657] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [658] send log_event.itm via log_event
Q [235] << true >>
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
P [663] << TimedOut({authenticate_prescription},90.0,now)
           and (forall u~Instant in birth(EC16_Rx_authentication_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({authenticate_prescription},90.0,u))) >>
S [668] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [670] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [670] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [671] send log_event.itm via log_event
Q [235] << true >>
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
P [676] << (drug_not_in_library@now and (exists v~Item that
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
S [681] accept AadlEvent via drug_not_in_library
Q [682] << drug_not_in_library@now >>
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
P [682] << drug_not_in_library@now >>
S [683] assign display_message.itm.value := iPCA_Types::Message::drug_not_in_library
Q [684] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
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
P [684] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
S [685] send display_message.itm via display_message
Q [686] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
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
P [686] << I[[display_message::itm::value,now]] = Message::drug_not_in_library >>
S [687] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Drug_Not_In_Library)
Q [689] << I[[log_event::itm::value::what,now]] = LoggedEvent::Drug_Not_In_Library >>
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
P [689] << I[[log_event::itm::value::what,now]] = LoggedEvent::Drug_Not_In_Library >>
S [690] send log_event.itm via log_event
Q [208] << true >>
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
P [695] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [700] accept AadlEvent via stop_button_pressed
Q [701] << stop_button_pressed@now >>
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
P [701] << stop_button_pressed@now >>
S [702] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [704] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [704] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [705] send log_event.itm via log_event
Q [235] << true >>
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
P [710] << TimedOut({check_prescription},90.0,now)
           and (forall u~Instant in birth(UC1_9_drug_not_in_library) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({check_prescription},90.0,u))) >>
S [715] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [717] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [717] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [718] send log_event.itm via log_event
Q [235] << true >>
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
P [723] << (hard_limit_violated@now and (exists v~Item that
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
S [728] accept AadlEvent via hard_limit_violated
Q [729] << hard_limit_violated@now >>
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
P [729] << hard_limit_violated@now >>
S [730] assign display_message.itm.value := iPCA_Types::Message::hard_limit_violated
Q [731] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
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
P [731] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
S [732] send display_message.itm via display_message
Q [733] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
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
P [733] << I[[display_message::itm::value,now]] = Message::hard_limit_violated >>
S [734] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Hard_Limit_Violated)
Q [736] << I[[log_event::itm::value::what,now]] = LoggedEvent::Hard_Limit_Violated >>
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
P [736] << I[[log_event::itm::value::what,now]] = LoggedEvent::Hard_Limit_Violated >>
S [737] send log_event.itm via log_event
Q [209] << true >>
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
P [742] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [747] accept AadlEvent via stop_button_pressed
Q [748] << stop_button_pressed@now >>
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
P [748] << stop_button_pressed@now >>
S [749] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [751] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [751] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [752] send log_event.itm via log_event
Q [235] << true >>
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
P [757] << TimedOut({hard_limit_violated},90.0,now)
           and (forall u~Instant in birth(EC3_hard_limit_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({hard_limit_violated},90.0,u))) >>
S [762] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [764] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [764] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [765] send log_event.itm via log_event
Q [235] << true >>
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
P [770] << (reject_soft_limit_exception@now and (exists v~Item that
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
S [775] accept AadlEvent via reject_soft_limit_exception
Q [776] << reject_soft_limit_exception@now >>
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
P [776] << reject_soft_limit_exception@now >>
S [777] assign display_message.itm.value := iPCA_Types::Message::Soft_Limit_Rejected
Q [778] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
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
P [778] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
S [779] send display_message.itm via display_message
Q [780] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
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
P [780] << I[[display_message::itm::value,now]] = Message::Soft_Limit_Rejected >>
S [781] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Soft_Limit_Rejected)
Q [783] << I[[log_event::itm::value::what,now]] = LoggedEvent::Soft_Limit_Rejected >>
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
P [783] << I[[log_event::itm::value::what,now]] = LoggedEvent::Soft_Limit_Rejected >>
S [784] send log_event.itm via log_event
Q [210] << true >>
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
P [789] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [794] accept AadlEvent via stop_button_pressed
Q [795] << stop_button_pressed@now >>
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
P [795] << stop_button_pressed@now >>
S [796] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [798] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [798] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [799] send log_event.itm via log_event
Q [235] << true >>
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
P [804] << TimedOut({reject_soft_limit_exception},90.0,now)
           and (forall u~Instant in birth(EC2_soft_limit_rejected) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({reject_soft_limit_exception},90.0,u))) >>
S [809] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [811] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [811] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [812] send log_event.itm via log_event
Q [235] << true >>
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
P [817] << (prescription_okay@now and (exists v~Item that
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
S [822] accept AadlEvent via prescription_okay
Q [823] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [823] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [825] assign display_message.itm.value := iPCA_Types::Message::Insert_Vial_and_Close_Door
Q [826] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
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
P [826] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [828] send display_message.itm via display_message
Q [829] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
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
P [829] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [831] send new AadlEvent() via begin_infusion
Q [832] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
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
P [832] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [834] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Approved)
Q [836] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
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
P [836] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [838] send log_event.itm via log_event
Q [212] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [212] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (door_closed@now and (exists v~Item that
                                       v in I[[door_closed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are
                  not ((door_closed@u and (exists v~Item that
                                             v in I[[door_closed::incomingBuffer::elements,u]]))
                                                 or TimedOut({display_message},180.0,u))) >>
S [848] accept AadlEvent via door_closed
Q [849] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [849] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [851] assign display_message.itm.value := iPCA_Types::Message::Attach_Tube
Q [852] << I[[display_message::itm::value,now]] = Message::Attach_Tube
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
P [852] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [854] send display_message.itm via display_message
Q [855] << I[[display_message::itm::value,now]] = Message::Attach_Tube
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
P [855] << I[[display_message::itm::value,now]] = Message::Attach_Tube
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [857] assign vial_loaded.itm.value := true
Q [858] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [858] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [860] send vial_loaded.itm via vial_loaded
Q [861] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [861] << I[[vial_loaded::itm::value,now]] = true and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [863] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Door_Closed)
Q [865] << I[[log_event::itm::value::what,now]] = LoggedEvent::Door_Closed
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
P [865] << I[[log_event::itm::value::what,now]] = LoggedEvent::Door_Closed
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [867] send log_event.itm via log_event
Q [214] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [214] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({door_closed},20.0,now)
           and (forall u~Instant in birth(UC1_11_display_attach_tube) ., now are
                  not TimedOut({door_closed},20.0,u)) >>
S [877] assign display_message.itm.value := iPCA_Types::Message::Press_start_to_begin_priming
Q [878] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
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
P [878] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [880] send display_message.itm via display_message
Q [881] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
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
P [881] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [883] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Ready_To_Prime)
Q [885] << I[[log_event::itm::value::what,now]] = LoggedEvent::Ready_To_Prime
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
P [885] << I[[log_event::itm::value::what,now]] = LoggedEvent::Ready_To_Prime
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [887] send log_event.itm via log_event
Q [216] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [216] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [897] accept AadlEvent via start_button_pressed
Q [898] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [898] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [900] assign display_message.itm.value := iPCA_Types::Message::Press_stop_to_end_priming
Q [901] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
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
P [901] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [903] send display_message.itm via display_message
Q [904] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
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
P [904] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [906] send new AadlEvent() via begin_priming
Q [907] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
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
P [907] << I[[display_message::itm::value,now]] = Message::Press_stop_to_end_priming
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [909] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Started)
Q [911] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Started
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
P [911] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Started
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [913] send log_event.itm via log_event
Q [218] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [218] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [923] accept AadlEvent via stop_button_pressed
Q [924] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [924] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [926] assign display_message.itm.value := iPCA_Types::Message::Insert_Needle_Then_Press_Start
Q [927] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [927] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [929] send display_message.itm via display_message
Q [930] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [930] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [932] send new AadlEvent() via end_priming
Q [933] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [933] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [935] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Stopped)
Q [937] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Stopped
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
P [937] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Stopped
               and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [939] send log_event.itm via log_event
Q [221] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [218] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({begin_priming},6.0,now)
           and (forall u~Instant in birth(UC1_12_prime_start) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},6.0,u))) >>
S [949] assign display_message.itm.value := iPCA_Types::Message::Priming_Failure
Q [950] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [950] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [951] send display_message.itm via display_message
Q [952] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [952] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [953] send new AadlEvent() via end_priming
Q [954] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [954] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [955] send new AadlEvent() via priming_failure
Q [956] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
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
P [956] << I[[display_message::itm::value,now]] = Message::Priming_Failure >>
S [957] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Priming_Failed)
Q [959] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Failed >>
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
P [959] << I[[log_event::itm::value::what,now]] = LoggedEvent::Priming_Failed >>
S [960] send log_event.itm via log_event
Q [219] << true >>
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
P [965] << (stop_button_pressed@now and (exists v~Item that
                                           v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},90.0,u))) >>
S [970] accept AadlEvent via stop_button_pressed
Q [971] << stop_button_pressed@now >>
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
P [971] << stop_button_pressed@now >>
S [972] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Acknowledged)
Q [974] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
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
P [974] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Acknowledged >>
S [975] send log_event.itm via log_event
Q [235] << true >>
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
P [980] << TimedOut({begin_priming},90.0,now)
           and (forall u~Instant in birth(EC6_display_priming_fail) ., now are
                  not ((stop_button_pressed@u and (exists v~Item that
                        v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({begin_priming},90.0,u))) >>
S [985] assign log_event.itm.value := new iPCA_Types::EventRecord(
          seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Failure_Timed_Out)
Q [987] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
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
P [987] << I[[log_event::itm::value::what,now]] = LoggedEvent::Failure_Timed_Out >>
S [988] send log_event.itm via log_event
Q [235] << true >>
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
P [221] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [998] accept AadlEvent via start_button_pressed
Q [999] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [999] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1001] send new AadlEvent() via begin_infusion
Q [1002] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1002] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1004] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Started)
Q [1006] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started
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
P [1006] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Started
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1008] send log_event.itm via log_event
Q [232] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1013] << TimedOut({display_message},180.0,now)
            and (forall u~Instant in birth(UC1_5_display_scan_wristband) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({display_message},180.0,u))) >>
S [1018] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)
Q [1020] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1020] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1022] send log_event.itm via log_event
Q [1023] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1023] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1025] send new AadlEvent() via long_pause
Q [222] << true >>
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
P [1030] << (authentication_pass@now and (exists v~Item that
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
S [1035] accept AadlEvent via authentication_pass
Q [1036] << authentication_pass@now >>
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
P [1036] << authentication_pass@now >>
S [1037] assign display_message.itm.value := iPCA_Types::Message::Scan_Wristband
Q [1038] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [1038] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [1039] send display_message.itm via display_message
Q [1040] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [1040] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [1041] send new AadlEvent() via do_scan
Q [1042] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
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
P [1042] << I[[display_message::itm::value,now]] = Message::Scan_Wristband >>
S [1043] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)
Q [1045] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>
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
P [1045] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>
S [1046] send log_event.itm via log_event
Q [201] << true >>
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
P [1051] << (scan_done@now and (exists v~Item that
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
S [1056] accept AadlEvent via scan_done
Q [222] << true >>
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
P [1061] << (authentication_fail@now and (exists v~Item that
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
S [1066] accept AadlEvent via authentication_fail
Q [222] << true >>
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
P [1071] << TimedOut({display_message},180.0,now)
            and (forall u~Instant in birth(UC1_7_display_scan_Rx) ., now are
                   not ((scan_done@u and (exists v~Item that
                                            v in I[[scan_done::incomingBuffer::elements,u]]))
                                                or TimedOut({display_message},180.0,u))) >>
S [1076] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)
Q [1078] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1078] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1080] send log_event.itm via log_event
Q [1081] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1081] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1083] send new AadlEvent() via long_pause
Q [223] << true >>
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
P [1088] << (authentication_pass@now and (exists v~Item that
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
S [1093] accept AadlEvent via authentication_pass
Q [1094] << authentication_pass@now >>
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
P [1094] << authentication_pass@now >>
S [1095] assign display_message.itm.value := iPCA_Types::Message::Scan_Rx
Q [1096] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [1096] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [1097] send display_message.itm via display_message
Q [1098] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [1098] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [1099] send new AadlEvent() via do_scan
Q [1100] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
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
P [1100] << I[[display_message::itm::value,now]] = Message::Scan_Rx >>
S [1101] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)
Q [1103] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>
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
P [1103] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>
S [1104] send log_event.itm via log_event
Q [204] << true >>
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
P [1109] << (scan_done@now and (exists v~Item that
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
S [1114] accept AadlEvent via scan_done
Q [223] << true >>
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
P [1119] << (authentication_fail@now and (exists v~Item that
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
S [1124] accept AadlEvent via authentication_fail
Q [223] << true >>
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
P [1129] << TimedOut({check_prescription},180.0,now)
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
S [1134] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)
Q [1136] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1136] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1138] send log_event.itm via log_event
Q [1139] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1139] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1141] send new AadlEvent() via long_pause
Q [224] << true >>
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
P [1146] << (authentication_pass@now and (exists v~Item that
                                            v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_check) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (prescription_okay@u and (exists v~Item that
                                   v in I[[prescription_okay::incomingBuffer::elements,u]])))) >>
S [1151] accept AadlEvent via authentication_pass
Q [1152] << authentication_pass@now >>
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
P [1152] << authentication_pass@now >>
S [1153] send new AadlEvent() via check_prescription
Q [1154] << authentication_pass@now >>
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
P [1154] << authentication_pass@now >>
S [1155] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)
Q [1157] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>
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
P [1157] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated >>
S [1158] send log_event.itm via log_event
Q [207] << true >>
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
P [212] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_10_display_insert_vial) ., now are
                  not ((door_closed@u and (exists v~Item that
                                             v in I[[door_closed::incomingBuffer::elements,u]]))
                                                 or TimedOut({display_message},180.0,u))) >>
S [1168] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)
Q [1170] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1170] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1173] send log_event.itm via log_event
Q [1174] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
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
P [1174] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1176] send new AadlEvent() via long_pause
Q [226] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [226] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_vial) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (door_closed@u and (exists v~Item that
                                  v in I[[door_closed::incomingBuffer::elements,u]])))) >>
S [1186] accept AadlEvent via authentication_pass
Q [1187] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1187] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1189] assign display_message.itm.value := iPCA_Types::Message::Insert_Vial_and_Close_Door
Q [1190] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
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
P [1190] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1192] send display_message.itm via display_message
Q [1193] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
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
P [1193] << I[[display_message::itm::value,now]] = Message::Insert_Vial_and_Close_Door
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1195] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)
Q [1197] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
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
P [1197] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1199] send log_event.itm via log_event
Q [212] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [226] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (door_closed@now and (exists v~Item that
                                       v in I[[door_closed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_vial) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (door_closed@u and (exists v~Item that
                                  v in I[[door_closed::incomingBuffer::elements,u]])))) >>
S [1209] accept AadlEvent via door_closed
Q [1210] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1210] << door_closed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1212] ->
Q [226] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [216] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_12_display_prime_pump) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [1221] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)
Q [1223] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1223] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1226] send log_event.itm via log_event
Q [1227] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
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
P [1227] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1229] send new AadlEvent() via long_pause
Q [228] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [228] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_prime) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1239] accept AadlEvent via authentication_pass
Q [1240] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1240] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1242] assign display_message.itm.value := iPCA_Types::Message::Press_start_to_begin_priming
Q [1243] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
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
P [1243] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1245] send display_message.itm via display_message
Q [1246] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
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
P [1246] << I[[display_message::itm::value,now]] = Message::Press_start_to_begin_priming
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1248] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)
Q [1250] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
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
P [1250] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1252] send log_event.itm via log_event
Q [216] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [228] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_prime) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1262] accept AadlEvent via start_button_pressed
Q [1263] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1263] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1265] ->
Q [228] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [221] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and TimedOut({display_message},180.0,now)
           and (forall u~Instant in birth(UC1_13_display_insert_needle) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or TimedOut({display_message},180.0,u))) >>
S [1274] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Inactivity_Timeout)
Q [1276] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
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
P [1276] << I[[log_event::itm::value::what,now]] = LoggedEvent::Inactivity_Timeout
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1279] send log_event.itm via log_event
Q [1280] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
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
P [1280] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1282] send new AadlEvent() via long_pause
Q [230] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [230] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (authentication_pass@now and (exists v~Item that
                                               v in
                                            I[[authentication_pass::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_needle) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1292] accept AadlEvent via authentication_pass
Q [1293] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1293] << authentication_pass@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1295] assign display_message.itm.value := iPCA_Types::Message::Insert_Needle_Then_Press_Start
Q [1296] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [1296] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1298] send display_message.itm via display_message
Q [1299] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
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
P [1299] << I[[display_message::itm::value,now]] = Message::Insert_Needle_Then_Press_Start
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1301] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Clinician_Reauthenticated)
Q [1303] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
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
P [1303] << I[[log_event::itm::value::what,now]] = LoggedEvent::Clinician_Reauthenticated
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1305] send log_event.itm via log_event
Q [221] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [230] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(EC24_needle) ., now are
                  not ((authentication_pass@u and (exists v~Item that
                        v in I[[authentication_pass::incomingBuffer::elements,u]]))
                            or (start_button_pressed@u and (exists v~Item that
                                  v in I[[start_button_pressed::incomingBuffer::elements,u]])))) >>
S [1315] accept AadlEvent via start_button_pressed
Q [1316] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1316] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1318] ->
Q [230] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1322] << (prescription_okay@now and (exists v~Item that
                                          v in
                                              I[[prescription_okay::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(EC24_check) ., now are
                   not ((authentication_pass@u and (exists v~Item that
                         v in I[[authentication_pass::incomingBuffer::elements,u]]))
                             or (prescription_okay@u and (exists v~Item that
                                   v in I[[prescription_okay::incomingBuffer::elements,u]])))) >>
S [1327] accept AadlEvent via prescription_okay
Q [1328] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1328] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1330] send new AadlEvent() via begin_infusion
Q [1331] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1331] << prescription_okay@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1333] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Prescription_Approved)
Q [1335] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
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
P [1335] << I[[log_event::itm::value::what,now]] = LoggedEvent::Prescription_Approved
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1337] send log_event.itm via log_event
Q [226] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [232] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1347] accept AadlEvent via stop_button_pressed
Q [1348] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1348] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1350] send new AadlEvent() via halt_infusion
Q [1351] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1351] << stop_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1353] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Stopped)
Q [1355] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped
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
P [1355] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Stopped
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1357] send log_event.itm via log_event
Q [234] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [234] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (start_button_pressed@now and (exists v~Item that
                                                v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (stop_button_pressed@u and (exists v~Item that
                                  v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [1367] accept AadlEvent via start_button_pressed
Q [1368] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1368] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1370] send new AadlEvent() via begin_infusion
Q [1371] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1371] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1373] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Resumed)
Q [1375] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Resumed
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
P [1375] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Resumed
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1377] send log_event.itm via log_event
Q [232] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [232] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1387] accept AadlEvent via start_button_pressed
Q [1388] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1388] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1390] send new AadlEvent() via begin_infusion
Q [1391] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1391] << start_button_pressed@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1393] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Start_Pressed)
Q [1395] << I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed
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
P [1395] << I[[log_event::itm::value::what,now]] = LoggedEvent::Start_Pressed
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1397] send log_event.itm via log_event
Q [232] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [232] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1407] accept AadlEvent via low_reservoir
Q [1408] << low_reservoir@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [1408] << low_reservoir@now and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1410] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Low)
Q [1412] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low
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
P [1412] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Low
                and I[[iPCA_Assertions::RxOKAY,now]] = true >>
S [1414] send log_event.itm via log_event
Q [232] << I[[iPCA_Assertions::RxOKAY,now]] = true >>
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
P [232] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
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
S [1424] accept AadlEvent via empty_reservoir
Q [1425] << empty_reservoir@now >>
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
P [1425] << empty_reservoir@now >>
S [1426] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Reservoir_Empty)
Q [1428] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>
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
P [1428] << I[[log_event::itm::value::what,now]] = LoggedEvent::Reservoir_Empty >>
S [1429] send log_event.itm via log_event
Q [235] << true >>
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
P [234] << (I[[iPCA_Assertions::RxOKAY,now]] = true)
           and (stop_button_pressed@now and (exists v~Item that
                                               v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(UC1_16_stop_button_pressed) ., now are
                  not ((start_button_pressed@u and (exists v~Item that
                        v in I[[start_button_pressed::incomingBuffer::elements,u]]))
                            or (stop_button_pressed@u and (exists v~Item that
                                  v in I[[stop_button_pressed::incomingBuffer::elements,u]])))) >>
S [1439] accept AadlEvent via stop_button_pressed
Q [1440] << stop_button_pressed@now >>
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
P [1440] << stop_button_pressed@now >>
S [1441] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Infusion_Ended)
Q [1443] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Ended >>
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
P [1443] << I[[log_event::itm::value::what,now]] = LoggedEvent::Infusion_Ended >>
S [1444] send log_event.itm via log_event
Q [235] << true >>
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
P [1449] << true >>
S [1453] assign display_message.itm.value := iPCA_Types::Message::Remove_Needle_Then_Press_Stop
Q [1454] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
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
P [1454] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
S [1455] send display_message.itm via display_message
Q [1456] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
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
P [1456] << I[[display_message::itm::value,now]] = Message::Remove_Needle_Then_Press_Stop >>
S [1457] assign sound_type.itm.value := iPCA_Types::PcaSound::Silence
Q [1458] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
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
P [1458] << I[[sound_type::itm::value,now]] = PcaSound::Silence >>
S [1459] send sound_type.itm via sound_type
Q [236] << true >>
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
P [1464] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_17_remove_needle) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1469] accept AadlEvent via stop_button_pressed
Q [1470] << stop_button_pressed@now >>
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
P [1470] << stop_button_pressed@now >>
S [1471] assign display_message.itm.value :=
           iPCA_Types::Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush
Q [1473] << I[[display_message::itm::value,now]] =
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
P [1473] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
S [1474] send display_message.itm via display_message
Q [1475] << I[[display_message::itm::value,now]] =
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
P [1475] << I[[display_message::itm::value,now]] =
                Message::Replace_Vial_With_Flushing_Liquid_Then_Press_Flush >>
S [1476] assign vial_loaded.itm.value := false
Q [1477] << I[[vial_loaded::itm::value,now]] = false >>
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
P [1477] << I[[vial_loaded::itm::value,now]] = false >>
S [1478] send vial_loaded.itm via vial_loaded
Q [1479] << I[[vial_loaded::itm::value,now]] = false >>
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
P [1479] << I[[vial_loaded::itm::value,now]] = false >>
S [1480] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Needle_Removed)
Q [1482] << I[[log_event::itm::value::what,now]] = LoggedEvent::Needle_Removed >>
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
P [1482] << I[[log_event::itm::value::what,now]] = LoggedEvent::Needle_Removed >>
S [1483] send log_event.itm via log_event
Q [237] << true >>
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
P [1488] << (flush_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[flush_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_2_display_replace_vial) ., now are
                   not (flush_button_pressed@u and (exists v~Item that
                         v in I[[flush_button_pressed::incomingBuffer::elements,u]]))) >>
S [1493] accept AadlEvent via flush_button_pressed
Q [1494] << flush_button_pressed@now >>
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
P [1494] << flush_button_pressed@now >>
S [1495] assign display_message.itm.value :=
           iPCA_Types::Message::Flushing_Press_Stop_To_End
Q [1497] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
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
P [1497] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1498] send display_message.itm via display_message
Q [1499] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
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
P [1499] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1500] send new AadlEvent() via begin_flushing
Q [1501] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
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
P [1501] << I[[display_message::itm::value,now]] = Message::Flushing_Press_Stop_To_End >>
S [1502] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Flushing_Started)
Q [1504] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Started >>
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
P [1504] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Started >>
S [1505] send log_event.itm via log_event
Q [238] << true >>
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
P [1510] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC8_5_flushing) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1515] accept AadlEvent via stop_button_pressed
Q [1516] << stop_button_pressed@now >>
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
P [1516] << stop_button_pressed@now >>
S [1517] assign display_message.itm.value :=
           iPCA_Types::Message::Remove_Flushing_Liquid_Then_Press_Stop
Q [1519] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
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
P [1519] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1520] send display_message.itm via display_message
Q [1521] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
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
P [1521] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1522] send new AadlEvent() via end_flushing
Q [1523] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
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
P [1523] << I[[display_message::itm::value,now]] = Message::Remove_Flushing_Liquid_Then_Press_Stop
                >>
S [1524] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Flushing_Stopped)
Q [1526] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Stopped >>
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
P [1526] << I[[log_event::itm::value::what,now]] = LoggedEvent::Flushing_Stopped >>
S [1527] send log_event.itm via log_event
Q [239] << true >>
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
P [1532] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_18_display_remove_vial) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [1537] accept AadlEvent via stop_button_pressed
Q [1538] << stop_button_pressed@now >>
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
P [1538] << stop_button_pressed@now >>
S [1539] assign display_message.itm.value := iPCA_Types::Message::turn_off
Q [1540] << I[[display_message::itm::value,now]] = Message::turn_off >>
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
P [1540] << I[[display_message::itm::value,now]] = Message::turn_off >>
S [1541] send display_message.itm via display_message
Q [1542] << I[[display_message::itm::value,now]] = Message::turn_off >>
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
P [1542] << I[[display_message::itm::value,now]] = Message::turn_off >>
S [1543] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Vial_Removed)
Q [1545] << I[[log_event::itm::value::what,now]] = LoggedEvent::Vial_Removed >>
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
P [1545] << I[[log_event::itm::value::what,now]] = LoggedEvent::Vial_Removed >>
S [1546] send log_event.itm via log_event
Q [240] << true >>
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
P [1551] << (turn_off@now and (exists v~Item that
                                 v in I[[turn_off::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(UC1_19_display_turn_off_pump) ., now are
                   not (turn_off@u and (exists v~Item that
                                          v in I[[turn_off::incomingBuffer::elements,u]]))) >>
S [1556] accept AadlEvent via turn_off
Q [1557] << turn_off@now >>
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
P [1557] << turn_off@now >>
S [1558] assign log_event.itm.value := new iPCA_Types::EventRecord(
           seconds(localClock.currentTime), iPCA_Types::LoggedEvent::Turned_Off)
Q [1560] << I[[log_event::itm::value::what,now]] = LoggedEvent::Turned_Off >>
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
P [1560] << I[[log_event::itm::value::what,now]] = LoggedEvent::Turned_Off >>
S [1561] send log_event.itm via log_event
Q [241] << true >>
```

Reduced in `BT_2` (its obligations derived from `Boss_Thread.i::UC1_19a.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `BT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end BT_1.Boss_Thread.i
