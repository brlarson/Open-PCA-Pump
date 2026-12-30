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
P [1992] << true >>
S [1992] ->
Q [2018] << (not (I[[alarm::itm::value,now]] = AlarmType::No_Alarm))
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
P [1993] << true >>
S [1993] ->
Q [2038] << (not (I[[warning::itm::value,now]] = WarningType::No_Warning))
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
P [1996] << true >>
S [1996] ->
Q [2068] << (not (I[[alarm::itm::value,now]] = AlarmType::No_Alarm))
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
P [1997] << true >>
S [1997] ->
Q [2088] << (not (I[[warning::itm::value,now]] = WarningType::No_Warning))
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
P [1999] << true >>
S [1999] ->
Q [2108] << (seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0)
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
P [2000] << true >>
S [2000] ->
Q [2146] << (seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0)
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
P [2008] << (alarm@now and (exists v~Item that
                              v in I[[alarm::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(watching) ., now are
                   not ((alarm@u and (exists v~Item that
                                        v in I[[alarm::incomingBuffer::elements,u]]))
                                            or (warning@u and (exists v~Item that
                                                  v in I[[warning::incomingBuffer::elements,u]]))))
                                                      >>
S [2013] accept AadlEvent via alarm
Q [1992] << true >>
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
P [2028] << (warning@now and (exists v~Item that
                                v in I[[warning::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(watching) ., now are
                   not ((alarm@u and (exists v~Item that
                                        v in I[[alarm::incomingBuffer::elements,u]]))
                                            or (warning@u and (exists v~Item that
                                                  v in I[[warning::incomingBuffer::elements,u]]))))
                                                      >>
S [2033] accept AadlEvent via warning
Q [1993] << true >>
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
P [2048] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(alerted) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [2053] accept AadlEvent via stop_button_pressed
Q [1995] << true >>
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
P [2058] << (alarm@now and (exists v~Item that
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
S [2063] accept AadlEvent via alarm
Q [1996] << true >>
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
P [2078] << (warning@now and (exists v~Item that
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
S [2083] accept AadlEvent via warning
Q [1997] << true >>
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
P [2098] << (start_button_pressed@now and (exists v~Item that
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
S [2103] accept AadlEvent via start_button_pressed
Q [1999] << true >>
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
P [2108] << seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0 >>
S [2113] send new AadlEvent() via alert_stop_start
Q [2114] << ALERT_STOP_START() >>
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
P [2114] << ALERT_STOP_START() >>
S [2115] assign one_before := latest
Q [2116] << I[[Alert_Sequence_Watcher::one_before,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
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
P [2116] << I[[Alert_Sequence_Watcher::one_before,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
S [2118] assign latest := seconds(localClock.currentTime)
Q [1991] << true >>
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
P [2123] << seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) > 600.0 >>
S [2128] assign one_before := latest
Q [2129] << I[[Alert_Sequence_Watcher::one_before,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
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
P [2129] << I[[Alert_Sequence_Watcher::one_before,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
S [2131] assign latest := seconds(localClock.currentTime)
Q [1991] << true >>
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
P [2136] << (start_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(stopped_alerted) ., now are
                   not (start_button_pressed@u and (exists v~Item that
                         v in I[[start_button_pressed::incomingBuffer::elements,u]]))) >>
S [2141] accept AadlEvent via start_button_pressed
Q [2000] << true >>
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
P [2146] << seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0 >>
S [2151] send new AadlEvent() via alert_stop_start
Q [2152] << ALERT_STOP_START() >>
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
P [2152] << ALERT_STOP_START() >>
S [2153] assign one_before := latest
Q [2154] << I[[Alert_Sequence_Watcher::one_before,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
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
P [2154] << I[[Alert_Sequence_Watcher::one_before,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
S [2156] assign latest := seconds(localClock.currentTime)
Q [1994] << true >>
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
P [2161] << seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) > 600.0 >>
S [2166] assign one_before := latest
Q [2167] << I[[Alert_Sequence_Watcher::one_before,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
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
P [2167] << I[[Alert_Sequence_Watcher::one_before,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
S [2169] assign latest := seconds(localClock.currentTime)
Q [1994] << true >>
```

Reduced in `ASW_2` (its obligations derived from `Alert_Sequence_Watcher.i::fewer_alerted.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end ASW_1.Alert_Sequence_Watcher.i
