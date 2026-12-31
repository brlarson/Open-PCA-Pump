import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# ASW_2:  ASW_1.po with atomic actions reduced

Generated from `ASW_2.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace ASW_2.Alert_Sequence_Watcher.i

/-- Alert_Sequence_Watcher.i: Serban's Theorem:  disjunction of execute conditions leaving state heard_alarm, <<M(heard_alarm)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1994] << true >>
S [1994] ->
Q [2020] << (not (I[[alarm::itm::value,now]] = AlarmType::No_Alarm))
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
P [1995] << true >>
S [1995] ->
Q [2040] << (not (I[[warning::itm::value,now]] = WarningType::No_Warning))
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
P [1998] << true >>
S [1998] ->
Q [2070] << (not (I[[alarm::itm::value,now]] = AlarmType::No_Alarm))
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
P [1999] << true >>
S [1999] ->
Q [2090] << (not (I[[warning::itm::value,now]] = WarningType::No_Warning))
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
P [2001] << true >>
S [2001] ->
Q [2110] << (seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0)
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
P [2002] << true >>
S [2002] ->
Q [2148] << (seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0)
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

/-- Alert_Sequence_Watcher.i: <<P>> -> <<M(alert_stop_start)>> for output on event port alert_stop_start (SendEventPort) in third.1

`P implies Q` at every instant `now`.

```
From: Alert_Sequence_Watcher.i::third.1
By: SendEventPort
P [2110] << seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0 >>
S [2115] ->
Q [1976] << ALERT_STOP_START() >>
``` -/
theorem «third.1.1» : holds (cond% << third_1_1 :  :
    ((realOf(I[[Alert_Sequence_Watcher::one_before,now]]) = realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]))
      and (realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]) = 600.0))
    implies
    ((seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0)
    implies
    ((seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
      realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- FIRST_OF_THREE is one_before (the ghost's axiom), the period 600 s
  have h1 : _ = _ := hA.1
  have h2 : _ = _ := hA.2
  rw [← h1, h2]; exact hP

/-- Alert_Sequence_Watcher.i: <<P and alert_stop_start@now and Occurs(alert_stop_start,now)>> -> <<Q>> for output on event port alert_stop_start (SendEventPort) in third.1

`P implies Q` at every instant `now`.

```
From: Alert_Sequence_Watcher.i::third.1
By: SendEventPort
P [2110] << (seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0)
            and alert_stop_start@now
            and Occurs(alert_stop_start,now) >>
S [2115] ->
Q [2116] << ALERT_STOP_START() >>
``` -/
theorem «third.1.2» : holds (cond% << third_1_2 : alert_stop_start~Occurrence :
    ((realOf(I[[Alert_Sequence_Watcher::one_before,now]]) = realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]))
      and (realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]) = 600.0))
    implies
    (((seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0) and alert_stop_start@now
      and Occurs(alert_stop_start,now))
    implies
    ((seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
      realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- FIRST_OF_THREE is one_before (the ghost's axiom), the period 600 s
  have h1 : _ = _ := hA.1
  have h2 : _ = _ := hA.2
  rw [← h1, h2]; exact hP.1

/-- Alert_Sequence_Watcher.i: <<P>> -> <<Q[one_before := latest]>> for assignment (Assignment, wp) in third.2

`P implies Q` at every instant `now`.

```
From: Alert_Sequence_Watcher.i::third.2
By: Assignment
P [2116] << ALERT_STOP_START() >>
S [2117] ->
Q [2118] << I[[Alert_Sequence_Watcher::latest,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
``` -/
theorem «third.2.1» : holds (cond% << third_2_1 :  :
    ((realOf(I[[Alert_Sequence_Watcher::one_before,now]]) = realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]))
      and (realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]) = 600.0))
    implies
    (((seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
      realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]])))
    implies
    (I[[Alert_Sequence_Watcher::latest,now]] = I[[Alert_Sequence_Watcher::latest,now]])) >>) := by
  simp only [holds, id]; intros; rfl

/-- Alert_Sequence_Watcher.i: <<P>> -> <<Q[one_before := latest]>> for assignment (Assignment, wp) in fewer.1

`P implies Q` at every instant `now`.

```
From: Alert_Sequence_Watcher.i::fewer.1
By: Assignment
P [2125] << seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) > 600.0 >>
S [2130] ->
Q [2131] << I[[Alert_Sequence_Watcher::latest,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
``` -/
theorem «fewer.1.1» : holds (cond% << fewer_1_1 :  :
    ((realOf(I[[Alert_Sequence_Watcher::one_before,now]]) = realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]))
      and (realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]) = 600.0))
    implies
    ((seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) > 600.0)
    implies
    (I[[Alert_Sequence_Watcher::latest,now]] = I[[Alert_Sequence_Watcher::latest,now]])) >>) := by
  simp only [holds, id]; intros; rfl

/-- Alert_Sequence_Watcher.i: <<P>> -> <<M(alert_stop_start)>> for output on event port alert_stop_start (SendEventPort) in third_alerted.1

`P implies Q` at every instant `now`.

```
From: Alert_Sequence_Watcher.i::third_alerted.1
By: SendEventPort
P [2148] << seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0 >>
S [2153] ->
Q [1976] << ALERT_STOP_START() >>
``` -/
theorem «third_alerted.1.1» : holds (cond% << third_alerted_1_1 :  :
    ((realOf(I[[Alert_Sequence_Watcher::one_before,now]]) = realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]))
      and (realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]) = 600.0))
    implies
    ((seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0)
    implies
    ((seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
      realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- FIRST_OF_THREE is one_before (the ghost's axiom), the period 600 s
  have h1 : _ = _ := hA.1
  have h2 : _ = _ := hA.2
  rw [← h1, h2]; exact hP

/-- Alert_Sequence_Watcher.i: <<P and alert_stop_start@now and Occurs(alert_stop_start,now)>> -> <<Q>> for output on event port alert_stop_start (SendEventPort) in third_alerted.1

`P implies Q` at every instant `now`.

```
From: Alert_Sequence_Watcher.i::third_alerted.1
By: SendEventPort
P [2148] << (seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0)
            and alert_stop_start@now
            and Occurs(alert_stop_start,now) >>
S [2153] ->
Q [2154] << ALERT_STOP_START() >>
``` -/
theorem «third_alerted.1.2» : holds (cond% << third_alerted_1_2 : alert_stop_start~Occurrence :
    ((realOf(I[[Alert_Sequence_Watcher::one_before,now]]) = realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]))
      and (realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]) = 600.0))
    implies
    (((seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0) and alert_stop_start@now
      and Occurs(alert_stop_start,now))
    implies
    ((seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
      realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- FIRST_OF_THREE is one_before (the ghost's axiom), the period 600 s
  have h1 : _ = _ := hA.1
  have h2 : _ = _ := hA.2
  rw [← h1, h2]; exact hP.1

/-- Alert_Sequence_Watcher.i: <<P>> -> <<Q[one_before := latest]>> for assignment (Assignment, wp) in third_alerted.2

`P implies Q` at every instant `now`.

```
From: Alert_Sequence_Watcher.i::third_alerted.2
By: Assignment
P [2154] << ALERT_STOP_START() >>
S [2155] ->
Q [2156] << I[[Alert_Sequence_Watcher::latest,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
``` -/
theorem «third_alerted.2.1» : holds (cond% << third_alerted_2_1 :  :
    ((realOf(I[[Alert_Sequence_Watcher::one_before,now]]) = realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]))
      and (realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]) = 600.0))
    implies
    (((seconds(now) - realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]) <=
      realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]])))
    implies
    (I[[Alert_Sequence_Watcher::latest,now]] = I[[Alert_Sequence_Watcher::latest,now]])) >>) := by
  simp only [holds, id]; intros; rfl

/-- Alert_Sequence_Watcher.i: <<P>> -> <<Q[one_before := latest]>> for assignment (Assignment, wp) in fewer_alerted.1

`P implies Q` at every instant `now`.

```
From: Alert_Sequence_Watcher.i::fewer_alerted.1
By: Assignment
P [2163] << seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) > 600.0 >>
S [2168] ->
Q [2169] << I[[Alert_Sequence_Watcher::latest,now]] = I[[Alert_Sequence_Watcher::latest,now]] >>
``` -/
theorem «fewer_alerted.1.1» : holds (cond% << fewer_alerted_1_1 :  :
    ((realOf(I[[Alert_Sequence_Watcher::one_before,now]]) = realOf(I[[iPCA_Assertions::FIRST_OF_THREE,now]]))
      and (realOf(I[[iPCA_Properties::Alert_Sequence_Period_s,now]]) = 600.0))
    implies
    ((seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) > 600.0)
    implies
    (I[[Alert_Sequence_Watcher::latest,now]] = I[[Alert_Sequence_Watcher::latest,now]])) >>) := by
  simp only [holds, id]; intros; rfl

end ASW_2.Alert_Sequence_Watcher.i
