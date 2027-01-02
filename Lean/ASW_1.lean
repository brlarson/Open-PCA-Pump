import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# ASW_1:  ASW_0.po with successions reduced

Generated from `ASW_1.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace ASW_1.Alert_Sequence_Watcher.i

/-- Alert_Sequence_Watcher.i: Serban's Theorem:  disjunction of execute conditions leaving state heard_alarm, <<M(heard_alarm)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1963] << true >>
S [1963] ->
Q [1989] << (not (I[[alarm::itm::value,now]] = AlarmType::No_Alarm))
            or (I[[alarm::itm::value,now]] = AlarmType::No_Alarm) >>
``` -/
theorem heard_alarm_serban : holds (cond% << heard_alarm_serban :  :
    ((realOf(I[[Alert_Sequence_Watcher::one_before,now]]) = realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]))
      and (realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]) = 600.0))
    implies
    ((not (I[[alarm::itm::value,now]] = AlarmType::No_Alarm)) or (I[[alarm::itm::value,now]] = AlarmType::No_Alarm)) >>) := by
  simp only [holds, id]; intros
  exact (Classical.em _).symm

/-- Alert_Sequence_Watcher.i: Serban's Theorem:  disjunction of execute conditions leaving state heard_warning, <<M(heard_warning)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1964] << true >>
S [1964] ->
Q [2009] << (not (I[[warning::itm::value,now]] = WarningType::No_Warning))
            or (I[[warning::itm::value,now]] = WarningType::No_Warning) >>
``` -/
theorem heard_warning_serban : holds (cond% << heard_warning_serban :  :
    ((realOf(I[[Alert_Sequence_Watcher::one_before,now]]) = realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]))
      and (realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]) = 600.0))
    implies
    ((not (I[[warning::itm::value,now]] = WarningType::No_Warning))
      or (I[[warning::itm::value,now]] = WarningType::No_Warning)) >>) := by
  simp only [holds, id]; intros
  exact (Classical.em _).symm

/-- Alert_Sequence_Watcher.i: Serban's Theorem:  disjunction of execute conditions leaving state stopped_alarm, <<M(stopped_alarm)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1967] << true >>
S [1967] ->
Q [2039] << (not (I[[alarm::itm::value,now]] = AlarmType::No_Alarm))
            or (I[[alarm::itm::value,now]] = AlarmType::No_Alarm) >>
``` -/
theorem stopped_alarm_serban : holds (cond% << stopped_alarm_serban :  :
    ((realOf(I[[Alert_Sequence_Watcher::one_before,now]]) = realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]))
      and (realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]) = 600.0))
    implies
    ((not (I[[alarm::itm::value,now]] = AlarmType::No_Alarm)) or (I[[alarm::itm::value,now]] = AlarmType::No_Alarm)) >>) := by
  simp only [holds, id]; intros
  exact (Classical.em _).symm

/-- Alert_Sequence_Watcher.i: Serban's Theorem:  disjunction of execute conditions leaving state stopped_warning, <<M(stopped_warning)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1968] << true >>
S [1968] ->
Q [2059] << (not (I[[warning::itm::value,now]] = WarningType::No_Warning))
            or (I[[warning::itm::value,now]] = WarningType::No_Warning) >>
``` -/
theorem stopped_warning_serban : holds (cond% << stopped_warning_serban :  :
    ((realOf(I[[Alert_Sequence_Watcher::one_before,now]]) = realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]))
      and (realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]) = 600.0))
    implies
    ((not (I[[warning::itm::value,now]] = WarningType::No_Warning))
      or (I[[warning::itm::value,now]] = WarningType::No_Warning)) >>) := by
  simp only [holds, id]; intros
  exact (Classical.em _).symm

/-- Alert_Sequence_Watcher.i: Serban's Theorem:  disjunction of execute conditions leaving state ended, <<M(ended)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1970] << true >>
S [1970] ->
Q [2079] << (seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0)
            or (seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) > 600.0) >>
``` -/
theorem ended_serban : holds (cond% << ended_serban :  :
    ((realOf(I[[Alert_Sequence_Watcher::one_before,now]]) = realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]))
      and (realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]) = 600.0))
    implies
    ((seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0)
      or (seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) > 600.0)) >>) := by
  simp only [holds, id]; intros
  exact le_or_gt _ _

/-- Alert_Sequence_Watcher.i: Serban's Theorem:  disjunction of execute conditions leaving state ended_alerted, <<M(ended_alerted)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1971] << true >>
S [1971] ->
Q [2117] << (seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0)
            or (seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) > 600.0) >>
``` -/
theorem ended_alerted_serban : holds (cond% << ended_alerted_serban :  :
    ((realOf(I[[Alert_Sequence_Watcher::one_before,now]]) = realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]))
      and (realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]) = 600.0))
    implies
    ((seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0)
      or (seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) > 600.0)) >>) := by
  simp only [holds, id]; intros
  exact le_or_gt _ _

/-! ### Alert_Sequence_Watcher.i::hear_alarm.1

Alert_Sequence_Watcher.i: <<P>> S1 <<Q>> in sequential composition for hear_alarm

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alert_Sequence_Watcher.i::hear_alarm
By: reduce succession
P [1979] << (alarm@now and (exists v~Item that
                              v in I[[alarm::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(watching) ., now are
                   not ((alarm@u and (exists v~Item that
                                        v in I[[alarm::incomingBuffer::elements,u]]))
                                            or (warning@u and (exists v~Item that
                                                  v in I[[warning::incomingBuffer::elements,u]]))))
                                                      >>
S [1984] accept AadlEvent via alarm
Q [1963] << true >>
```

Reduced in `ASW_2` (its obligations derived from `Alert_Sequence_Watcher.i::hear_alarm.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::hear_warning.1

Alert_Sequence_Watcher.i: <<P>> S1 <<Q>> in sequential composition for hear_warning

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alert_Sequence_Watcher.i::hear_warning
By: reduce succession
P [1999] << (warning@now and (exists v~Item that
                                v in I[[warning::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(watching) ., now are
                   not ((alarm@u and (exists v~Item that
                                        v in I[[alarm::incomingBuffer::elements,u]]))
                                            or (warning@u and (exists v~Item that
                                                  v in I[[warning::incomingBuffer::elements,u]]))))
                                                      >>
S [2004] accept AadlEvent via warning
Q [1964] << true >>
```

Reduced in `ASW_2` (its obligations derived from `Alert_Sequence_Watcher.i::hear_warning.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::stop.1

Alert_Sequence_Watcher.i: <<P>> S1 <<Q>> in sequential composition for stop

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alert_Sequence_Watcher.i::stop
By: reduce succession
P [2019] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(alerted) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [2024] accept AadlEvent via stop_button_pressed
Q [1966] << true >>
```

Reduced in `ASW_2` (its obligations derived from `Alert_Sequence_Watcher.i::stop.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::hear_alarm_stopped.1

Alert_Sequence_Watcher.i: <<P>> S1 <<Q>> in sequential composition for hear_alarm_stopped

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alert_Sequence_Watcher.i::hear_alarm_stopped
By: reduce succession
P [2029] << (alarm@now and (exists v~Item that
                              v in I[[alarm::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(stopped) ., now are
                   not ((alarm@u and (exists v~Item that
                                        v in I[[alarm::incomingBuffer::elements,u]]))
                                            or (warning@u and (exists v~Item that
                                                  v in I[[warning::incomingBuffer::elements,u]]))
                                                      or
                                                      (start_button_pressed@u
                                                      and (exists v~Item that
                                                            v in
                                           I[[start_button_pressed::incomingBuffer::elements,u]]))))
                                                                >>
S [2034] accept AadlEvent via alarm
Q [1967] << true >>
```

Reduced in `ASW_2` (its obligations derived from `Alert_Sequence_Watcher.i::hear_alarm_stopped.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::hear_warning_stopped.1

Alert_Sequence_Watcher.i: <<P>> S1 <<Q>> in sequential composition for hear_warning_stopped

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alert_Sequence_Watcher.i::hear_warning_stopped
By: reduce succession
P [2049] << (warning@now and (exists v~Item that
                                v in I[[warning::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(stopped) ., now are
                   not ((alarm@u and (exists v~Item that
                                        v in I[[alarm::incomingBuffer::elements,u]]))
                                            or (warning@u and (exists v~Item that
                                                  v in I[[warning::incomingBuffer::elements,u]]))
                                                      or
                                                      (start_button_pressed@u
                                                      and (exists v~Item that
                                                            v in
                                           I[[start_button_pressed::incomingBuffer::elements,u]]))))
                                                                >>
S [2054] accept AadlEvent via warning
Q [1968] << true >>
```

Reduced in `ASW_2` (its obligations derived from `Alert_Sequence_Watcher.i::hear_warning_stopped.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::start_.1

Alert_Sequence_Watcher.i: <<P>> S1 <<Q>> in sequential composition for start_

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alert_Sequence_Watcher.i::start_
By: reduce succession
P [2069] << (start_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(stopped) ., now are
                   not ((alarm@u and (exists v~Item that
                                        v in I[[alarm::incomingBuffer::elements,u]]))
                                            or (warning@u and (exists v~Item that
                                                  v in I[[warning::incomingBuffer::elements,u]]))
                                                      or
                                                      (start_button_pressed@u
                                                      and (exists v~Item that
                                                            v in
                                           I[[start_button_pressed::incomingBuffer::elements,u]]))))
                                                                >>
S [2074] accept AadlEvent via start_button_pressed
Q [1970] << true >>
```

Reduced in `ASW_2` (its obligations derived from `Alert_Sequence_Watcher.i::start_.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::third.1

Alert_Sequence_Watcher.i: <<P>> S1 <<Q1>> in sequential composition for third

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alert_Sequence_Watcher.i::third
By: reduce succession
P [2079] << seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0 >>
S [2084] send new AadlEvent() via alert_stop_start
Q [2085] << ALERT_STOP_START() >>
```

Reduced in `ASW_2` (its obligations derived from `Alert_Sequence_Watcher.i::third.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::third.2

Alert_Sequence_Watcher.i: <<Q1>> S2 <<Q2>> in sequential composition for third

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alert_Sequence_Watcher.i::third
By: reduce succession
P [2085] << ALERT_STOP_START() >>
S [2086] assign one_before := latest
Q [2087] << I[[Alert_Sequence_Watcher::one_before,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
```

Reduced in `ASW_2` (its obligations derived from `Alert_Sequence_Watcher.i::third.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::third.3

Alert_Sequence_Watcher.i: <<Q2>> S3 <<Q>> in sequential composition for third

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alert_Sequence_Watcher.i::third
By: reduce succession
P [2087] << I[[Alert_Sequence_Watcher::one_before,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
S [2089] assign latest := seconds(localClock.currentTime)
Q [1962] << true >>
```

Reduced in `ASW_2` (its obligations derived from `Alert_Sequence_Watcher.i::third.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::fewer.1

Alert_Sequence_Watcher.i: <<P>> S1 <<Q1>> in sequential composition for fewer

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alert_Sequence_Watcher.i::fewer
By: reduce succession
P [2094] << seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) > 600.0 >>
S [2099] assign one_before := latest
Q [2100] << I[[Alert_Sequence_Watcher::one_before,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
```

Reduced in `ASW_2` (its obligations derived from `Alert_Sequence_Watcher.i::fewer.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::fewer.2

Alert_Sequence_Watcher.i: <<Q1>> S2 <<Q>> in sequential composition for fewer

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alert_Sequence_Watcher.i::fewer
By: reduce succession
P [2100] << I[[Alert_Sequence_Watcher::one_before,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
S [2102] assign latest := seconds(localClock.currentTime)
Q [1962] << true >>
```

Reduced in `ASW_2` (its obligations derived from `Alert_Sequence_Watcher.i::fewer.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::start_alerted.1

Alert_Sequence_Watcher.i: <<P>> S1 <<Q>> in sequential composition for start_alerted

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alert_Sequence_Watcher.i::start_alerted
By: reduce succession
P [2107] << (start_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(stopped_alerted) ., now are
                   not (start_button_pressed@u and (exists v~Item that
                         v in I[[start_button_pressed::incomingBuffer::elements,u]]))) >>
S [2112] accept AadlEvent via start_button_pressed
Q [1971] << true >>
```

Reduced in `ASW_2` (its obligations derived from `Alert_Sequence_Watcher.i::start_alerted.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::third_alerted.1

Alert_Sequence_Watcher.i: <<P>> S1 <<Q1>> in sequential composition for third_alerted

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alert_Sequence_Watcher.i::third_alerted
By: reduce succession
P [2117] << seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0 >>
S [2122] send new AadlEvent() via alert_stop_start
Q [2123] << ALERT_STOP_START() >>
```

Reduced in `ASW_2` (its obligations derived from `Alert_Sequence_Watcher.i::third_alerted.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::third_alerted.2

Alert_Sequence_Watcher.i: <<Q1>> S2 <<Q2>> in sequential composition for third_alerted

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alert_Sequence_Watcher.i::third_alerted
By: reduce succession
P [2123] << ALERT_STOP_START() >>
S [2124] assign one_before := latest
Q [2125] << I[[Alert_Sequence_Watcher::one_before,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
```

Reduced in `ASW_2` (its obligations derived from `Alert_Sequence_Watcher.i::third_alerted.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::third_alerted.3

Alert_Sequence_Watcher.i: <<Q2>> S3 <<Q>> in sequential composition for third_alerted

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alert_Sequence_Watcher.i::third_alerted
By: reduce succession
P [2125] << I[[Alert_Sequence_Watcher::one_before,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
S [2127] assign latest := seconds(localClock.currentTime)
Q [1965] << true >>
```

Reduced in `ASW_2` (its obligations derived from `Alert_Sequence_Watcher.i::third_alerted.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::fewer_alerted.1

Alert_Sequence_Watcher.i: <<P>> S1 <<Q1>> in sequential composition for fewer_alerted

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alert_Sequence_Watcher.i::fewer_alerted
By: reduce succession
P [2132] << seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) > 600.0 >>
S [2137] assign one_before := latest
Q [2138] << I[[Alert_Sequence_Watcher::one_before,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
```

Reduced in `ASW_2` (its obligations derived from `Alert_Sequence_Watcher.i::fewer_alerted.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::fewer_alerted.2

Alert_Sequence_Watcher.i: <<Q1>> S2 <<Q>> in sequential composition for fewer_alerted

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alert_Sequence_Watcher.i::fewer_alerted
By: reduce succession
P [2138] << I[[Alert_Sequence_Watcher::one_before,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
S [2140] assign latest := seconds(localClock.currentTime)
Q [1965] << true >>
```

Reduced in `ASW_2` (its obligations derived from `Alert_Sequence_Watcher.i::fewer_alerted.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end ASW_1.Alert_Sequence_Watcher.i
