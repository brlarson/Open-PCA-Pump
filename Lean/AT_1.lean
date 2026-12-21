import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# AT_1:  AT_0.po with successions reduced

Generated from `AT_1.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace AT_1.Alarm_Thread.i

/-! ### Alarm_Thread.i::go.1.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for go.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::go.1
By: reduce succession
P [514] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and I[[iPCA_Assertions::NO_ALARM,now]] = true
               and I[[iPCA_Assertions::NO_WARNING,now]] = true >>
S [557] assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm
Q [558] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::go.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::go.1.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for go.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::go.1
By: reduce succession
P [558] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
S [560] send alarm.itm via alarm
Q [556] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::go.1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::go.2.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for go.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::go.2
By: reduce succession
P [514] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and I[[iPCA_Assertions::NO_ALARM,now]] = true
               and I[[iPCA_Assertions::NO_WARNING,now]] = true >>
S [565] assign warning.itm.value := iPCA_Types::WarningType::No_Warning
Q [566] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::go.2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::go.2.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for go.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::go.2
By: reduce succession
P [566] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
S [568] send warning.itm via warning
Q [564] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::go.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Thread.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in go

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::go
By: reduce fork
P [514] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm)
           and (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (I[[iPCA_Assertions::NO_ALARM,now]] = true)
           and (I[[iPCA_Assertions::NO_WARNING,now]] = true) >>
S [573] ->
Q [519] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
``` -/
theorem «go.3» :
    holds (cond% << go_3 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
    ((max_dose_warning@now implies (I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true))
      and (hard_limit_violation@now implies (I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true))
      and (empty_res@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (low_res@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (pump_hpt@now implies (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true))
      and (upstream_occlusion@now implies (I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true))
      and (downstream_occlusion@now implies (I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true))
      and (priming_failure@now implies (I[[iPCA_Assertions::PRIME_FAIL,now]] = true))
      and (cp_reset_alarm@now implies (I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)) and (drug_not_in_library@now
      implies (I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true))
      and (defective_btty@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))))
      and (low_battery_warning@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])))) and
      (voltage_oor@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
      realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
      and (basal_overinfusion@now implies (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true))
      and (bolus_overinfusion@now implies (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true))
      and (square_bolus_overinfusion@now implies (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
      and (basal_underinfusion@now implies (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true))
      and (bolus_underinfusion@now implies (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true))
      and (square_bolus_underinfusion@now implies (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
      and (I[[door_open::itm::value,now]] = I[[iPCA_Assertions::DOOR_OPEN,now]]))
    implies
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm)
      and (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
      and (I[[iPCA_Assertions::NO_ALARM,now]] = true) and (I[[iPCA_Assertions::NO_WARNING,now]] = true))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)) >>) := by
  po_tauto

/-! ### Alarm_Thread.i::md.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for md

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::md
By: reduce succession
P [519] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (max_dose_warning@now and (exists v~Item that
                                            v in
                                               I[[max_dose_warning::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or
                                                      (hard_limit_violation@u
                                                      and (exists v~Item that
                                                            v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                or
                                                                (empty_res@u and (exists v~Item that
                                                                      v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (low_res@u
                                                                          and (exists v~Item that
                                                                                v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                  (priming_failure@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                  I[[priming_failure::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                         (pump_hpt@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (defective_btty@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (low_battery_warning@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[low_battery_warning::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [583] accept AadlEvent via max_dose_warning
Q [584] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and max_dose_warning@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::md.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::md.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for md.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::md.2.1
By: reduce succession
P [584] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and max_dose_warning@now >>
S [597] assign currentWarning := iPCA_Types::WarningType::at_max_drug_per_hour
Q [594] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::md.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::md.2.2.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for md.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::md.2.2
By: reduce succession
P [584] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and max_dose_warning@now >>
S [602] assign warning.itm.value := iPCA_Types::WarningType::at_max_drug_per_hour
Q [603] << I[[warning::itm::value,now]] = WarningType::at_max_drug_per_hour >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::md.2.2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::md.2.2.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for md.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::md.2.2
By: reduce succession
P [603] << I[[warning::itm::value,now]] = WarningType::at_max_drug_per_hour >>
S [605] send warning.itm via warning
Q [601] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::md.2.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::md.2.3.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for md.2.3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::md.2.3
By: reduce succession
P [584] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and max_dose_warning@now >>
S [610] send new AadlEvent() via pump_at_KVO_rate
Q [609] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::md.2.3.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Thread.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in md.2

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::md.2
By: reduce fork
P [584] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm)
           and max_dose_warning@now
           and (I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour) >>
S [616] ->
Q [523] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
``` -/
theorem «md.2.4» :
    holds (cond% << md_2_4 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
    ((max_dose_warning@now implies (I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true))
      and (hard_limit_violation@now implies (I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true))
      and (empty_res@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (low_res@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (pump_hpt@now implies (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true))
      and (upstream_occlusion@now implies (I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true))
      and (downstream_occlusion@now implies (I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true))
      and (priming_failure@now implies (I[[iPCA_Assertions::PRIME_FAIL,now]] = true))
      and (cp_reset_alarm@now implies (I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)) and (drug_not_in_library@now
      implies (I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true))
      and (defective_btty@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))))
      and (low_battery_warning@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])))) and
      (voltage_oor@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
      realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
      and (basal_overinfusion@now implies (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true))
      and (bolus_overinfusion@now implies (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true))
      and (square_bolus_overinfusion@now implies (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
      and (basal_underinfusion@now implies (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true))
      and (bolus_underinfusion@now implies (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true))
      and (square_bolus_underinfusion@now implies (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
      and (I[[door_open::itm::value,now]] = I[[iPCA_Assertions::DOOR_OPEN,now]]))
    implies
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm) and max_dose_warning@now
      and (I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour))
    implies
    (I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour)) >>) := by
  po_tauto

/-! ### Alarm_Thread.i::hlv.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for hlv

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::hlv
By: reduce succession
P [519] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (hard_limit_violation@now and (exists v~Item that
                                                v in
                                           I[[hard_limit_violation::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or
                                                      (hard_limit_violation@u
                                                      and (exists v~Item that
                                                            v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                or
                                                                (empty_res@u and (exists v~Item that
                                                                      v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (low_res@u
                                                                          and (exists v~Item that
                                                                                v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                  (priming_failure@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                  I[[priming_failure::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                         (pump_hpt@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (defective_btty@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (low_battery_warning@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[low_battery_warning::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [628] accept AadlEvent via hard_limit_violation
Q [629] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and hard_limit_violation@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::hlv.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::hlv.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for hlv.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::hlv.2.1
By: reduce succession
P [629] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and hard_limit_violation@now >>
S [641] assign currentWarning := iPCA_Types::WarningType::hard_limit_violated
Q [638] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::hlv.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::hlv.2.2.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for hlv.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::hlv.2.2
By: reduce succession
P [629] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and hard_limit_violation@now >>
S [646] assign warning.itm.value := iPCA_Types::WarningType::hard_limit_violated
Q [647] << I[[warning::itm::value,now]] = WarningType::hard_limit_violated >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::hlv.2.2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::hlv.2.2.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for hlv.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::hlv.2.2
By: reduce succession
P [647] << I[[warning::itm::value,now]] = WarningType::hard_limit_violated >>
S [649] send warning.itm via warning
Q [645] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::hlv.2.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Thread.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in hlv.2

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::hlv.2
By: reduce fork
P [629] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm)
           and hard_limit_violation@now
           and (I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated) >>
S [654] ->
Q [526] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated >>
``` -/
theorem «hlv.2.3» :
    holds (cond% << hlv_2_3 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
    ((max_dose_warning@now implies (I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true))
      and (hard_limit_violation@now implies (I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true))
      and (empty_res@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (low_res@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (pump_hpt@now implies (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true))
      and (upstream_occlusion@now implies (I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true))
      and (downstream_occlusion@now implies (I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true))
      and (priming_failure@now implies (I[[iPCA_Assertions::PRIME_FAIL,now]] = true))
      and (cp_reset_alarm@now implies (I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)) and (drug_not_in_library@now
      implies (I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true))
      and (defective_btty@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))))
      and (low_battery_warning@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])))) and
      (voltage_oor@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
      realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
      and (basal_overinfusion@now implies (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true))
      and (bolus_overinfusion@now implies (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true))
      and (square_bolus_overinfusion@now implies (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
      and (basal_underinfusion@now implies (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true))
      and (bolus_underinfusion@now implies (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true))
      and (square_bolus_underinfusion@now implies (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
      and (I[[door_open::itm::value,now]] = I[[iPCA_Assertions::DOOR_OPEN,now]]))
    implies
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm) and hard_limit_violation@now
      and (I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated))
    implies
    (I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated)) >>) := by
  po_tauto

/-! ### Alarm_Thread.i::er.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for er

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::er
By: reduce succession
P [519] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (empty_res@now and (exists v~Item that
                                     v in I[[empty_res::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or
                                                      (hard_limit_violation@u
                                                      and (exists v~Item that
                                                            v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                or
                                                                (empty_res@u and (exists v~Item that
                                                                      v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (low_res@u
                                                                          and (exists v~Item that
                                                                                v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                  (priming_failure@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                  I[[priming_failure::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                         (pump_hpt@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (defective_btty@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (low_battery_warning@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[low_battery_warning::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [666] accept AadlEvent via empty_res
Q [667] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and empty_res@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::er.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for er.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::er.2.1
By: reduce succession
P [667] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and empty_res@now >>
S [680] assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir
Q [677] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::er.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er.2.2.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for er.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::er.2.2
By: reduce succession
P [667] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and empty_res@now >>
S [685] assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir
Q [686] << I[[alarm::itm::value,now]] = AlarmType::Empty_Reservoir >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::er.2.2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er.2.2.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for er.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::er.2.2
By: reduce succession
P [686] << I[[alarm::itm::value,now]] = AlarmType::Empty_Reservoir >>
S [688] send alarm.itm via alarm
Q [684] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::er.2.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er.2.3.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for er.2.3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::er.2.3
By: reduce succession
P [667] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and empty_res@now >>
S [693] send new AadlEvent() via stop_pumping_completely
Q [692] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::er.2.3.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Thread.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in er.2

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::er.2
By: reduce fork
P [667] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and empty_res@now
           and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir) >>
S [699] ->
Q [529] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
``` -/
theorem «er.2.4» :
    holds (cond% << er_2_4 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
    ((max_dose_warning@now implies (I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true))
      and (hard_limit_violation@now implies (I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true))
      and (empty_res@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (low_res@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (pump_hpt@now implies (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true))
      and (upstream_occlusion@now implies (I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true))
      and (downstream_occlusion@now implies (I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true))
      and (priming_failure@now implies (I[[iPCA_Assertions::PRIME_FAIL,now]] = true))
      and (cp_reset_alarm@now implies (I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)) and (drug_not_in_library@now
      implies (I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true))
      and (defective_btty@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))))
      and (low_battery_warning@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])))) and
      (voltage_oor@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
      realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
      and (basal_overinfusion@now implies (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true))
      and (bolus_overinfusion@now implies (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true))
      and (square_bolus_overinfusion@now implies (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
      and (basal_underinfusion@now implies (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true))
      and (bolus_underinfusion@now implies (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true))
      and (square_bolus_underinfusion@now implies (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
      and (I[[door_open::itm::value,now]] = I[[iPCA_Assertions::DOOR_OPEN,now]]))
    implies
    (((I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning) and empty_res@now
      and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir)) >>) := by
  po_tauto

/-! ### Alarm_Thread.i::lr.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for lr

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::lr
By: reduce succession
P [519] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (low_res@now and (exists v~Item that
                                   v in I[[low_res::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or
                                                      (hard_limit_violation@u
                                                      and (exists v~Item that
                                                            v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                or
                                                                (empty_res@u and (exists v~Item that
                                                                      v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (low_res@u
                                                                          and (exists v~Item that
                                                                                v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                  (priming_failure@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                  I[[priming_failure::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                         (pump_hpt@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (defective_btty@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (low_battery_warning@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[low_battery_warning::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [711] accept AadlEvent via low_res
Q [712] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and low_res@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::lr.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lr.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for lr.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::lr.2.1
By: reduce succession
P [712] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and low_res@now >>
S [724] assign currentWarning := iPCA_Types::WarningType::Low_Reservoir
Q [721] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::lr.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lr.2.2.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for lr.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::lr.2.2
By: reduce succession
P [712] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and low_res@now >>
S [729] assign warning.itm.value := iPCA_Types::WarningType::Low_Reservoir
Q [730] << I[[warning::itm::value,now]] = WarningType::Low_Reservoir >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::lr.2.2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lr.2.2.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for lr.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::lr.2.2
By: reduce succession
P [730] << I[[warning::itm::value,now]] = WarningType::Low_Reservoir >>
S [732] send warning.itm via warning
Q [728] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::lr.2.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Thread.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in lr.2

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::lr.2
By: reduce fork
P [712] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm)
           and low_res@now
           and (I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir) >>
S [737] ->
Q [532] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir >>
``` -/
theorem «lr.2.3» :
    holds (cond% << lr_2_3 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
    ((max_dose_warning@now implies (I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true))
      and (hard_limit_violation@now implies (I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true))
      and (empty_res@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (low_res@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (pump_hpt@now implies (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true))
      and (upstream_occlusion@now implies (I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true))
      and (downstream_occlusion@now implies (I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true))
      and (priming_failure@now implies (I[[iPCA_Assertions::PRIME_FAIL,now]] = true))
      and (cp_reset_alarm@now implies (I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)) and (drug_not_in_library@now
      implies (I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true))
      and (defective_btty@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))))
      and (low_battery_warning@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])))) and
      (voltage_oor@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
      realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
      and (basal_overinfusion@now implies (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true))
      and (bolus_overinfusion@now implies (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true))
      and (square_bolus_overinfusion@now implies (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
      and (basal_underinfusion@now implies (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true))
      and (bolus_underinfusion@now implies (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true))
      and (square_bolus_underinfusion@now implies (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
      and (I[[door_open::itm::value,now]] = I[[iPCA_Assertions::DOOR_OPEN,now]]))
    implies
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm) and low_res@now
      and (I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir))
    implies
    (I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir)) >>) := by
  po_tauto

/-! ### Alarm_Thread.i::pf.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for pf

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::pf
By: reduce succession
P [519] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (priming_failure@now and (exists v~Item that
                                           v in I[[priming_failure::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or
                                                      (hard_limit_violation@u
                                                      and (exists v~Item that
                                                            v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                or
                                                                (empty_res@u and (exists v~Item that
                                                                      v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (low_res@u
                                                                          and (exists v~Item that
                                                                                v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                  (priming_failure@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                  I[[priming_failure::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                         (pump_hpt@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (defective_btty@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (low_battery_warning@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[low_battery_warning::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [749] accept AadlEvent via priming_failure
Q [750] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and priming_failure@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::pf.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::pf.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for pf.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::pf.2.1
By: reduce succession
P [750] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and priming_failure@now >>
S [762] assign currentWarning := iPCA_Types::WarningType::Priming_Failure
Q [759] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::pf.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::pf.2.2.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for pf.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::pf.2.2
By: reduce succession
P [750] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and priming_failure@now >>
S [767] assign warning.itm.value := iPCA_Types::WarningType::Priming_Failure
Q [768] << I[[warning::itm::value,now]] = WarningType::Priming_Failure >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::pf.2.2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::pf.2.2.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for pf.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::pf.2.2
By: reduce succession
P [768] << I[[warning::itm::value,now]] = WarningType::Priming_Failure >>
S [770] send warning.itm via warning
Q [766] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::pf.2.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Thread.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in pf.2

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::pf.2
By: reduce fork
P [750] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm)
           and priming_failure@now
           and (I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure) >>
S [775] ->
Q [535] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure >>
``` -/
theorem «pf.2.3» :
    holds (cond% << pf_2_3 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
    ((max_dose_warning@now implies (I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true))
      and (hard_limit_violation@now implies (I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true))
      and (empty_res@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (low_res@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (pump_hpt@now implies (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true))
      and (upstream_occlusion@now implies (I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true))
      and (downstream_occlusion@now implies (I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true))
      and (priming_failure@now implies (I[[iPCA_Assertions::PRIME_FAIL,now]] = true))
      and (cp_reset_alarm@now implies (I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)) and (drug_not_in_library@now
      implies (I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true))
      and (defective_btty@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))))
      and (low_battery_warning@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])))) and
      (voltage_oor@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
      realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
      and (basal_overinfusion@now implies (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true))
      and (bolus_overinfusion@now implies (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true))
      and (square_bolus_overinfusion@now implies (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
      and (basal_underinfusion@now implies (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true))
      and (bolus_underinfusion@now implies (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true))
      and (square_bolus_underinfusion@now implies (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
      and (I[[door_open::itm::value,now]] = I[[iPCA_Assertions::DOOR_OPEN,now]]))
    implies
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm) and priming_failure@now
      and (I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure))
    implies
    (I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure)) >>) := by
  po_tauto

/-! ### Alarm_Thread.i::ph.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for ph

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ph
By: reduce succession
P [519] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (pump_hpt@now and (exists v~Item that
                                    v in I[[pump_hpt::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or
                                                      (hard_limit_violation@u
                                                      and (exists v~Item that
                                                            v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                or
                                                                (empty_res@u and (exists v~Item that
                                                                      v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (low_res@u
                                                                          and (exists v~Item that
                                                                                v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                  (priming_failure@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                  I[[priming_failure::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                         (pump_hpt@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (defective_btty@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (low_battery_warning@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[low_battery_warning::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [787] accept AadlEvent via pump_hpt
Q [788] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and pump_hpt@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ph.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for ph.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ph.2.1
By: reduce succession
P [788] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and pump_hpt@now >>
S [801] assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated
Q [798] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ph.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph.2.2.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for ph.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ph.2.2
By: reduce succession
P [788] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and pump_hpt@now >>
S [806] assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated
Q [807] << I[[alarm::itm::value,now]] = AlarmType::Pump_Overheated >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ph.2.2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph.2.2.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for ph.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ph.2.2
By: reduce succession
P [807] << I[[alarm::itm::value,now]] = AlarmType::Pump_Overheated >>
S [809] send alarm.itm via alarm
Q [805] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ph.2.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph.2.3.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for ph.2.3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ph.2.3
By: reduce succession
P [788] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and pump_hpt@now >>
S [814] send new AadlEvent() via stop_pumping_completely
Q [813] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ph.2.3.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Thread.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in ph.2

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::ph.2
By: reduce fork
P [788] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and pump_hpt@now
           and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated) >>
S [820] ->
Q [538] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
``` -/
theorem «ph.2.4» :
    holds (cond% << ph_2_4 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
    ((max_dose_warning@now implies (I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true))
      and (hard_limit_violation@now implies (I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true))
      and (empty_res@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (low_res@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (pump_hpt@now implies (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true))
      and (upstream_occlusion@now implies (I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true))
      and (downstream_occlusion@now implies (I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true))
      and (priming_failure@now implies (I[[iPCA_Assertions::PRIME_FAIL,now]] = true))
      and (cp_reset_alarm@now implies (I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)) and (drug_not_in_library@now
      implies (I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true))
      and (defective_btty@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))))
      and (low_battery_warning@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])))) and
      (voltage_oor@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
      realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
      and (basal_overinfusion@now implies (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true))
      and (bolus_overinfusion@now implies (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true))
      and (square_bolus_overinfusion@now implies (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
      and (basal_underinfusion@now implies (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true))
      and (bolus_underinfusion@now implies (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true))
      and (square_bolus_underinfusion@now implies (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
      and (I[[door_open::itm::value,now]] = I[[iPCA_Assertions::DOOR_OPEN,now]]))
    implies
    (((I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning) and pump_hpt@now
      and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated)) >>) := by
  po_tauto

/-! ### Alarm_Thread.i::d.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for d

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::d
By: reduce succession
P [519] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (defective_btty@now and (exists v~Item that
                                          v in I[[defective_btty::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or
                                                      (hard_limit_violation@u
                                                      and (exists v~Item that
                                                            v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                or
                                                                (empty_res@u and (exists v~Item that
                                                                      v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (low_res@u
                                                                          and (exists v~Item that
                                                                                v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                  (priming_failure@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                  I[[priming_failure::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                         (pump_hpt@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (defective_btty@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (low_battery_warning@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[low_battery_warning::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [832] accept AadlEvent via defective_btty
Q [833] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and defective_btty@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::d.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for d.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::d.2.1
By: reduce succession
P [833] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and defective_btty@now >>
S [846] assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery
Q [843] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::d.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d.2.2.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for d.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::d.2.2
By: reduce succession
P [833] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and defective_btty@now >>
S [851] assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery
Q [852] << I[[alarm::itm::value,now]] = AlarmType::Defective_Battery >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::d.2.2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d.2.2.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for d.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::d.2.2
By: reduce succession
P [852] << I[[alarm::itm::value,now]] = AlarmType::Defective_Battery >>
S [854] send alarm.itm via alarm
Q [850] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::d.2.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d.2.3.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for d.2.3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::d.2.3
By: reduce succession
P [833] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and defective_btty@now >>
S [859] send new AadlEvent() via stop_pumping_completely
Q [858] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::d.2.3.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Thread.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in d.2

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::d.2
By: reduce fork
P [833] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and defective_btty@now
           and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery) >>
S [865] ->
Q [541] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
``` -/
theorem «d.2.4» :
    holds (cond% << d_2_4 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
    ((max_dose_warning@now implies (I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true))
      and (hard_limit_violation@now implies (I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true))
      and (empty_res@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (low_res@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (pump_hpt@now implies (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true))
      and (upstream_occlusion@now implies (I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true))
      and (downstream_occlusion@now implies (I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true))
      and (priming_failure@now implies (I[[iPCA_Assertions::PRIME_FAIL,now]] = true))
      and (cp_reset_alarm@now implies (I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)) and (drug_not_in_library@now
      implies (I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true))
      and (defective_btty@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))))
      and (low_battery_warning@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])))) and
      (voltage_oor@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
      realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
      and (basal_overinfusion@now implies (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true))
      and (bolus_overinfusion@now implies (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true))
      and (square_bolus_overinfusion@now implies (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
      and (basal_underinfusion@now implies (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true))
      and (bolus_underinfusion@now implies (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true))
      and (square_bolus_underinfusion@now implies (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
      and (I[[door_open::itm::value,now]] = I[[iPCA_Assertions::DOOR_OPEN,now]]))
    implies
    (((I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning) and defective_btty@now
      and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
      or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- M(btty), its first disjunct
  exact Or.inl hP.2.2

/-! ### Alarm_Thread.i::btlo.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for btlo

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::btlo
By: reduce succession
P [519] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (low_battery_warning@now and (exists v~Item that
                                               v in
                                            I[[low_battery_warning::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or
                                                      (hard_limit_violation@u
                                                      and (exists v~Item that
                                                            v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                or
                                                                (empty_res@u and (exists v~Item that
                                                                      v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (low_res@u
                                                                          and (exists v~Item that
                                                                                v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                  (priming_failure@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                  I[[priming_failure::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                         (pump_hpt@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (defective_btty@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (low_battery_warning@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[low_battery_warning::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [877] accept AadlEvent via low_battery_warning
Q [878] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and low_battery_warning@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::btlo.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::btlo.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for btlo.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::btlo.2.1
By: reduce succession
P [878] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and low_battery_warning@now >>
S [891] assign currentAlarm := iPCA_Types::AlarmType::Low_Battery
Q [888] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::btlo.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::btlo.2.2.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for btlo.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::btlo.2.2
By: reduce succession
P [878] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and low_battery_warning@now >>
S [896] assign alarm.itm.value := iPCA_Types::AlarmType::Low_Battery
Q [897] << I[[alarm::itm::value,now]] = AlarmType::Low_Battery >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::btlo.2.2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::btlo.2.2.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for btlo.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::btlo.2.2
By: reduce succession
P [897] << I[[alarm::itm::value,now]] = AlarmType::Low_Battery >>
S [899] send alarm.itm via alarm
Q [895] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::btlo.2.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::btlo.2.3.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for btlo.2.3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::btlo.2.3
By: reduce succession
P [878] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and low_battery_warning@now >>
S [904] send new AadlEvent() via pump_at_KVO_rate
Q [903] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::btlo.2.3.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Thread.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in btlo.2

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::btlo.2
By: reduce fork
P [878] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and low_battery_warning@now
           and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery) >>
S [910] ->
Q [541] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
``` -/
theorem «btlo.2.4» :
    holds (cond% << btlo_2_4 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
    ((max_dose_warning@now implies (I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true))
      and (hard_limit_violation@now implies (I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true))
      and (empty_res@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (low_res@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (pump_hpt@now implies (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true))
      and (upstream_occlusion@now implies (I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true))
      and (downstream_occlusion@now implies (I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true))
      and (priming_failure@now implies (I[[iPCA_Assertions::PRIME_FAIL,now]] = true))
      and (cp_reset_alarm@now implies (I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)) and (drug_not_in_library@now
      implies (I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true))
      and (defective_btty@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))))
      and (low_battery_warning@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])))) and
      (voltage_oor@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
      realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
      and (basal_overinfusion@now implies (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true))
      and (bolus_overinfusion@now implies (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true))
      and (square_bolus_overinfusion@now implies (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
      and (basal_underinfusion@now implies (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true))
      and (bolus_underinfusion@now implies (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true))
      and (square_bolus_underinfusion@now implies (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
      and (I[[door_open::itm::value,now]] = I[[iPCA_Assertions::DOOR_OPEN,now]]))
    implies
    (((I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning) and low_battery_warning@now
      and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
      or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)) >>) := by
  po_tauto

/-! ### Alarm_Thread.i::reset_max_dose.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_max_dose

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_max_dose
By: reduce succession
P [523] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(max_dose) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [922] accept AadlEvent via cp_reset_alarm
Q [923] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
               and cp_reset_alarm@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_max_dose.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_max_dose.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for reset_max_dose.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_max_dose.2.1
By: reduce succession
P [923] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
               and cp_reset_alarm@now >>
S [936] assign currentWarning := iPCA_Types::WarningType::No_Warning
Q [933] << I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_max_dose.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_max_dose.2.2.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_max_dose.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_max_dose.2.2
By: reduce succession
P [923] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
               and cp_reset_alarm@now >>
S [941] assign warning.itm.value := iPCA_Types::WarningType::No_Warning
Q [942] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_max_dose.2.2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_max_dose.2.2.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for reset_max_dose.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_max_dose.2.2
By: reduce succession
P [942] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
S [944] send warning.itm via warning
Q [940] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_max_dose.2.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_max_dose.2.3.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for reset_max_dose.2.3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_max_dose.2.3
By: reduce succession
P [923] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
               and cp_reset_alarm@now >>
S [951] assign currentAlarm := iPCA_Types::AlarmType::No_Alarm
Q [948] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_max_dose.2.3.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_max_dose.2.4.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_max_dose.2.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_max_dose.2.4
By: reduce succession
P [923] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
               and cp_reset_alarm@now >>
S [956] assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm
Q [957] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_max_dose.2.4.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_max_dose.2.4.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for reset_max_dose.2.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_max_dose.2.4
By: reduce succession
P [957] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
S [959] send alarm.itm via alarm
Q [955] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_max_dose.2.4.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Thread.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in reset_max_dose.2

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_max_dose.2
By: reduce fork
P [923] << cp_reset_alarm@now
           and (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm) >>
S [966] ->
Q [519] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
``` -/
theorem «reset_max_dose.2.5» :
    holds (cond% << reset_max_dose_2_5 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
    ((max_dose_warning@now implies (I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true))
      and (hard_limit_violation@now implies (I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true))
      and (empty_res@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (low_res@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (pump_hpt@now implies (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true))
      and (upstream_occlusion@now implies (I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true))
      and (downstream_occlusion@now implies (I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true))
      and (priming_failure@now implies (I[[iPCA_Assertions::PRIME_FAIL,now]] = true))
      and (cp_reset_alarm@now implies (I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)) and (drug_not_in_library@now
      implies (I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true))
      and (defective_btty@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))))
      and (low_battery_warning@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])))) and
      (voltage_oor@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
      realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
      and (basal_overinfusion@now implies (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true))
      and (bolus_overinfusion@now implies (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true))
      and (square_bolus_overinfusion@now implies (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
      and (basal_underinfusion@now implies (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true))
      and (bolus_underinfusion@now implies (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true))
      and (square_bolus_underinfusion@now implies (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
      and (I[[door_open::itm::value,now]] = I[[iPCA_Assertions::DOOR_OPEN,now]]))
    implies
    ((cp_reset_alarm@now and (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
      and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)) >>) := by
  po_tauto

/-! ### Alarm_Thread.i::reset_hard_limit.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_hard_limit

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_hard_limit
By: reduce succession
P [526] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(hard_limit) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [978] accept AadlEvent via cp_reset_alarm
Q [979] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated
               and cp_reset_alarm@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_hard_limit.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_hard_limit.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for reset_hard_limit.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_hard_limit.2.1
By: reduce succession
P [979] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated
               and cp_reset_alarm@now >>
S [992] assign currentWarning := iPCA_Types::WarningType::No_Warning
Q [989] << I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_hard_limit.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_hard_limit.2.2.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_hard_limit.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_hard_limit.2.2
By: reduce succession
P [979] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated
               and cp_reset_alarm@now >>
S [997] assign warning.itm.value := iPCA_Types::WarningType::No_Warning
Q [998] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_hard_limit.2.2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_hard_limit.2.2.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for reset_hard_limit.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_hard_limit.2.2
By: reduce succession
P [998] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
S [1000] send warning.itm via warning
Q [996] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_hard_limit.2.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_hard_limit.2.3.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for reset_hard_limit.2.3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_hard_limit.2.3
By: reduce succession
P [979] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated
               and cp_reset_alarm@now >>
S [1007] assign currentAlarm := iPCA_Types::AlarmType::No_Alarm
Q [1004] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_hard_limit.2.3.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_hard_limit.2.4.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_hard_limit.2.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_hard_limit.2.4
By: reduce succession
P [979] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated
               and cp_reset_alarm@now >>
S [1012] assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm
Q [1013] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_hard_limit.2.4.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_hard_limit.2.4.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for reset_hard_limit.2.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_hard_limit.2.4
By: reduce succession
P [1013] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
S [1015] send alarm.itm via alarm
Q [1011] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_hard_limit.2.4.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Thread.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in reset_hard_limit.2

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_hard_limit.2
By: reduce fork
P [979] << cp_reset_alarm@now
           and (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm) >>
S [1022] ->
Q [519] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
``` -/
theorem «reset_hard_limit.2.5» :
    holds (cond% << reset_hard_limit_2_5 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
    ((max_dose_warning@now implies (I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true))
      and (hard_limit_violation@now implies (I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true))
      and (empty_res@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (low_res@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (pump_hpt@now implies (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true))
      and (upstream_occlusion@now implies (I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true))
      and (downstream_occlusion@now implies (I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true))
      and (priming_failure@now implies (I[[iPCA_Assertions::PRIME_FAIL,now]] = true))
      and (cp_reset_alarm@now implies (I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)) and (drug_not_in_library@now
      implies (I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true))
      and (defective_btty@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))))
      and (low_battery_warning@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])))) and
      (voltage_oor@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
      realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
      and (basal_overinfusion@now implies (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true))
      and (bolus_overinfusion@now implies (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true))
      and (square_bolus_overinfusion@now implies (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
      and (basal_underinfusion@now implies (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true))
      and (bolus_underinfusion@now implies (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true))
      and (square_bolus_underinfusion@now implies (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
      and (I[[door_open::itm::value,now]] = I[[iPCA_Assertions::DOOR_OPEN,now]]))
    implies
    ((cp_reset_alarm@now and (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
      and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)) >>) := by
  po_tauto

/-! ### Alarm_Thread.i::reset_empty.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_empty

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_empty
By: reduce succession
P [529] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(empty) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [1034] accept AadlEvent via cp_reset_alarm
Q [1035] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir
                and cp_reset_alarm@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_empty.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_empty.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for reset_empty.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_empty.2.1
By: reduce succession
P [1035] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir
                and cp_reset_alarm@now >>
S [1048] assign currentWarning := iPCA_Types::WarningType::No_Warning
Q [1045] << I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_empty.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_empty.2.2.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_empty.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_empty.2.2
By: reduce succession
P [1035] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir
                and cp_reset_alarm@now >>
S [1053] assign warning.itm.value := iPCA_Types::WarningType::No_Warning
Q [1054] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_empty.2.2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_empty.2.2.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for reset_empty.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_empty.2.2
By: reduce succession
P [1054] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
S [1056] send warning.itm via warning
Q [1052] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_empty.2.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_empty.2.3.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for reset_empty.2.3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_empty.2.3
By: reduce succession
P [1035] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir
                and cp_reset_alarm@now >>
S [1063] assign currentAlarm := iPCA_Types::AlarmType::No_Alarm
Q [1060] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_empty.2.3.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_empty.2.4.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_empty.2.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_empty.2.4
By: reduce succession
P [1035] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir
                and cp_reset_alarm@now >>
S [1068] assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm
Q [1069] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_empty.2.4.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_empty.2.4.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for reset_empty.2.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_empty.2.4
By: reduce succession
P [1069] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
S [1071] send alarm.itm via alarm
Q [1067] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_empty.2.4.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Thread.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in reset_empty.2

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_empty.2
By: reduce fork
P [1035] << cp_reset_alarm@now
            and (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
            and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm) >>
S [1078] ->
Q [519] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
``` -/
theorem «reset_empty.2.5» :
    holds (cond% << reset_empty_2_5 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
    ((max_dose_warning@now implies (I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true))
      and (hard_limit_violation@now implies (I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true))
      and (empty_res@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (low_res@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (pump_hpt@now implies (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true))
      and (upstream_occlusion@now implies (I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true))
      and (downstream_occlusion@now implies (I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true))
      and (priming_failure@now implies (I[[iPCA_Assertions::PRIME_FAIL,now]] = true))
      and (cp_reset_alarm@now implies (I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)) and (drug_not_in_library@now
      implies (I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true))
      and (defective_btty@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))))
      and (low_battery_warning@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])))) and
      (voltage_oor@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
      realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
      and (basal_overinfusion@now implies (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true))
      and (bolus_overinfusion@now implies (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true))
      and (square_bolus_overinfusion@now implies (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
      and (basal_underinfusion@now implies (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true))
      and (bolus_underinfusion@now implies (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true))
      and (square_bolus_underinfusion@now implies (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
      and (I[[door_open::itm::value,now]] = I[[iPCA_Assertions::DOOR_OPEN,now]]))
    implies
    ((cp_reset_alarm@now and (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
      and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)) >>) := by
  po_tauto

/-! ### Alarm_Thread.i::reset_low.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_low

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_low
By: reduce succession
P [532] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(low) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [1090] accept AadlEvent via cp_reset_alarm
Q [1091] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir
                and cp_reset_alarm@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_low.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_low.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for reset_low.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_low.2.1
By: reduce succession
P [1091] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir
                and cp_reset_alarm@now >>
S [1104] assign currentWarning := iPCA_Types::WarningType::No_Warning
Q [1101] << I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_low.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_low.2.2.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_low.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_low.2.2
By: reduce succession
P [1091] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir
                and cp_reset_alarm@now >>
S [1109] assign warning.itm.value := iPCA_Types::WarningType::No_Warning
Q [1110] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_low.2.2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_low.2.2.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for reset_low.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_low.2.2
By: reduce succession
P [1110] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
S [1112] send warning.itm via warning
Q [1108] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_low.2.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_low.2.3.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for reset_low.2.3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_low.2.3
By: reduce succession
P [1091] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir
                and cp_reset_alarm@now >>
S [1119] assign currentAlarm := iPCA_Types::AlarmType::No_Alarm
Q [1116] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_low.2.3.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_low.2.4.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_low.2.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_low.2.4
By: reduce succession
P [1091] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir
                and cp_reset_alarm@now >>
S [1124] assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm
Q [1125] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_low.2.4.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_low.2.4.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for reset_low.2.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_low.2.4
By: reduce succession
P [1125] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
S [1127] send alarm.itm via alarm
Q [1123] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_low.2.4.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Thread.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in reset_low.2

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_low.2
By: reduce fork
P [1091] << cp_reset_alarm@now
            and (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
            and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm) >>
S [1134] ->
Q [519] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
``` -/
theorem «reset_low.2.5» :
    holds (cond% << reset_low_2_5 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
    ((max_dose_warning@now implies (I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true))
      and (hard_limit_violation@now implies (I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true))
      and (empty_res@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (low_res@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (pump_hpt@now implies (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true))
      and (upstream_occlusion@now implies (I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true))
      and (downstream_occlusion@now implies (I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true))
      and (priming_failure@now implies (I[[iPCA_Assertions::PRIME_FAIL,now]] = true))
      and (cp_reset_alarm@now implies (I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)) and (drug_not_in_library@now
      implies (I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true))
      and (defective_btty@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))))
      and (low_battery_warning@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])))) and
      (voltage_oor@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
      realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
      and (basal_overinfusion@now implies (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true))
      and (bolus_overinfusion@now implies (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true))
      and (square_bolus_overinfusion@now implies (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
      and (basal_underinfusion@now implies (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true))
      and (bolus_underinfusion@now implies (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true))
      and (square_bolus_underinfusion@now implies (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
      and (I[[door_open::itm::value,now]] = I[[iPCA_Assertions::DOOR_OPEN,now]]))
    implies
    ((cp_reset_alarm@now and (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
      and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)) >>) := by
  po_tauto

/-! ### Alarm_Thread.i::reset_prime_fail.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_prime_fail

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_prime_fail
By: reduce succession
P [535] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(prime_fail) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [1146] accept AadlEvent via cp_reset_alarm
Q [1147] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure
                and cp_reset_alarm@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_prime_fail.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_prime_fail.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for reset_prime_fail.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_prime_fail.2.1
By: reduce succession
P [1147] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure
                and cp_reset_alarm@now >>
S [1160] assign currentWarning := iPCA_Types::WarningType::No_Warning
Q [1157] << I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_prime_fail.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_prime_fail.2.2.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_prime_fail.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_prime_fail.2.2
By: reduce succession
P [1147] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure
                and cp_reset_alarm@now >>
S [1165] assign warning.itm.value := iPCA_Types::WarningType::No_Warning
Q [1166] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_prime_fail.2.2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_prime_fail.2.2.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for reset_prime_fail.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_prime_fail.2.2
By: reduce succession
P [1166] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
S [1168] send warning.itm via warning
Q [1164] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_prime_fail.2.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_prime_fail.2.3.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for reset_prime_fail.2.3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_prime_fail.2.3
By: reduce succession
P [1147] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure
                and cp_reset_alarm@now >>
S [1175] assign currentAlarm := iPCA_Types::AlarmType::No_Alarm
Q [1172] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_prime_fail.2.3.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_prime_fail.2.4.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_prime_fail.2.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_prime_fail.2.4
By: reduce succession
P [1147] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure
                and cp_reset_alarm@now >>
S [1180] assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm
Q [1181] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_prime_fail.2.4.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_prime_fail.2.4.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for reset_prime_fail.2.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_prime_fail.2.4
By: reduce succession
P [1181] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
S [1183] send alarm.itm via alarm
Q [1179] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_prime_fail.2.4.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Thread.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in reset_prime_fail.2

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_prime_fail.2
By: reduce fork
P [1147] << cp_reset_alarm@now
            and (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
            and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm) >>
S [1190] ->
Q [519] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
``` -/
theorem «reset_prime_fail.2.5» :
    holds (cond% << reset_prime_fail_2_5 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
    ((max_dose_warning@now implies (I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true))
      and (hard_limit_violation@now implies (I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true))
      and (empty_res@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (low_res@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (pump_hpt@now implies (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true))
      and (upstream_occlusion@now implies (I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true))
      and (downstream_occlusion@now implies (I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true))
      and (priming_failure@now implies (I[[iPCA_Assertions::PRIME_FAIL,now]] = true))
      and (cp_reset_alarm@now implies (I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)) and (drug_not_in_library@now
      implies (I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true))
      and (defective_btty@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))))
      and (low_battery_warning@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])))) and
      (voltage_oor@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
      realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
      and (basal_overinfusion@now implies (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true))
      and (bolus_overinfusion@now implies (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true))
      and (square_bolus_overinfusion@now implies (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
      and (basal_underinfusion@now implies (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true))
      and (bolus_underinfusion@now implies (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true))
      and (square_bolus_underinfusion@now implies (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
      and (I[[door_open::itm::value,now]] = I[[iPCA_Assertions::DOOR_OPEN,now]]))
    implies
    ((cp_reset_alarm@now and (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
      and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)) >>) := by
  po_tauto

/-! ### Alarm_Thread.i::reset_pump_hot.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_pump_hot

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_pump_hot
By: reduce succession
P [538] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(pump_hot) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [1202] accept AadlEvent via cp_reset_alarm
Q [1203] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated
                and cp_reset_alarm@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_pump_hot.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_pump_hot.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for reset_pump_hot.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_pump_hot.2.1
By: reduce succession
P [1203] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated
                and cp_reset_alarm@now >>
S [1216] assign currentWarning := iPCA_Types::WarningType::No_Warning
Q [1213] << I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_pump_hot.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_pump_hot.2.2.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_pump_hot.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_pump_hot.2.2
By: reduce succession
P [1203] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated
                and cp_reset_alarm@now >>
S [1221] assign warning.itm.value := iPCA_Types::WarningType::No_Warning
Q [1222] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_pump_hot.2.2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_pump_hot.2.2.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for reset_pump_hot.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_pump_hot.2.2
By: reduce succession
P [1222] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
S [1224] send warning.itm via warning
Q [1220] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_pump_hot.2.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_pump_hot.2.3.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for reset_pump_hot.2.3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_pump_hot.2.3
By: reduce succession
P [1203] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated
                and cp_reset_alarm@now >>
S [1231] assign currentAlarm := iPCA_Types::AlarmType::No_Alarm
Q [1228] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_pump_hot.2.3.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_pump_hot.2.4.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_pump_hot.2.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_pump_hot.2.4
By: reduce succession
P [1203] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated
                and cp_reset_alarm@now >>
S [1236] assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm
Q [1237] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_pump_hot.2.4.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_pump_hot.2.4.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for reset_pump_hot.2.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_pump_hot.2.4
By: reduce succession
P [1237] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
S [1239] send alarm.itm via alarm
Q [1235] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_pump_hot.2.4.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Thread.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in reset_pump_hot.2

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_pump_hot.2
By: reduce fork
P [1203] << cp_reset_alarm@now
            and (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
            and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm) >>
S [1246] ->
Q [519] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
``` -/
theorem «reset_pump_hot.2.5» :
    holds (cond% << reset_pump_hot_2_5 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
    ((max_dose_warning@now implies (I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true))
      and (hard_limit_violation@now implies (I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true))
      and (empty_res@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (low_res@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (pump_hpt@now implies (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true))
      and (upstream_occlusion@now implies (I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true))
      and (downstream_occlusion@now implies (I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true))
      and (priming_failure@now implies (I[[iPCA_Assertions::PRIME_FAIL,now]] = true))
      and (cp_reset_alarm@now implies (I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)) and (drug_not_in_library@now
      implies (I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true))
      and (defective_btty@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))))
      and (low_battery_warning@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])))) and
      (voltage_oor@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
      realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
      and (basal_overinfusion@now implies (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true))
      and (bolus_overinfusion@now implies (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true))
      and (square_bolus_overinfusion@now implies (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
      and (basal_underinfusion@now implies (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true))
      and (bolus_underinfusion@now implies (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true))
      and (square_bolus_underinfusion@now implies (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
      and (I[[door_open::itm::value,now]] = I[[iPCA_Assertions::DOOR_OPEN,now]]))
    implies
    ((cp_reset_alarm@now and (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
      and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)) >>) := by
  po_tauto

/-! ### Alarm_Thread.i::reset_btty.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_btty

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_btty
By: reduce succession
P [541] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(btty) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [1258] accept AadlEvent via cp_reset_alarm
Q [1259] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
                or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
                and cp_reset_alarm@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_btty.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_btty.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for reset_btty.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_btty.2.1
By: reduce succession
P [1259] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
                or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
                and cp_reset_alarm@now >>
S [1273] assign currentWarning := iPCA_Types::WarningType::No_Warning
Q [1270] << I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_btty.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_btty.2.2.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_btty.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_btty.2.2
By: reduce succession
P [1259] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
                or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
                and cp_reset_alarm@now >>
S [1278] assign warning.itm.value := iPCA_Types::WarningType::No_Warning
Q [1279] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_btty.2.2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_btty.2.2.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for reset_btty.2.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_btty.2.2
By: reduce succession
P [1279] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
S [1281] send warning.itm via warning
Q [1277] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_btty.2.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_btty.2.3.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for reset_btty.2.3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_btty.2.3
By: reduce succession
P [1259] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
                or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
                and cp_reset_alarm@now >>
S [1288] assign currentAlarm := iPCA_Types::AlarmType::No_Alarm
Q [1285] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_btty.2.3.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_btty.2.4.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reset_btty.2.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_btty.2.4
By: reduce succession
P [1259] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
                or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
                and cp_reset_alarm@now >>
S [1293] assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm
Q [1294] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_btty.2.4.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_btty.2.4.2

Alarm_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for reset_btty.2.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset_btty.2.4
By: reduce succession
P [1294] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
S [1296] send alarm.itm via alarm
Q [1292] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset_btty.2.4.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Thread.i: <<F and Q1 and ... and Qn>> -> <<Q>> for fork (ForkJoin) in reset_btty.2

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_btty.2
By: reduce fork
P [1259] << cp_reset_alarm@now
            and (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
            and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm) >>
S [1303] ->
Q [519] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
``` -/
theorem «reset_btty.2.5» :
    holds (cond% << reset_btty_2_5 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
    ((max_dose_warning@now implies (I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true))
      and (hard_limit_violation@now implies (I[[iPCA_Assertions::HARD_LIMIT_VIOLATED,now]] = true))
      and (empty_res@now implies (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))
      and (low_res@now implies (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true))
      and (pump_hpt@now implies (I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true))
      and (upstream_occlusion@now implies (I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true))
      and (downstream_occlusion@now implies (I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true))
      and (priming_failure@now implies (I[[iPCA_Assertions::PRIME_FAIL,now]] = true))
      and (cp_reset_alarm@now implies (I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)) and (drug_not_in_library@now
      implies (I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true))
      and (defective_btty@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]))))
      and (low_battery_warning@now implies ((realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]])))) and
      (voltage_oor@now implies ((realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) or realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]) >
      realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]))))
      and (basal_overinfusion@now implies (I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true))
      and (bolus_overinfusion@now implies (I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true))
      and (square_bolus_overinfusion@now implies (I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true))
      and (basal_underinfusion@now implies (I[[iPCA_Assertions::BASAL_UNDER_INFUSION,now]] = true))
      and (bolus_underinfusion@now implies (I[[iPCA_Assertions::BOLUS_UNDER_INFUSION,now]] = true))
      and (square_bolus_underinfusion@now implies (I[[iPCA_Assertions::SQUARE_UNDER_INFUSION,now]] = true))
      and (I[[door_open::itm::value,now]] = I[[iPCA_Assertions::DOOR_OPEN,now]]))
    implies
    ((cp_reset_alarm@now and (I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
      and (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)) >>) := by
  po_tauto

/-! ### Alarm_Thread.i::quit_normal.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for quit_normal

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::quit_normal
By: reduce succession
P [519] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (quit@now and (exists v~Item that
                                v in I[[quit::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or
                                                      (hard_limit_violation@u
                                                      and (exists v~Item that
                                                            v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                or
                                                                (empty_res@u and (exists v~Item that
                                                                      v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (low_res@u
                                                                          and (exists v~Item that
                                                                                v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                  (priming_failure@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                  I[[priming_failure::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                         (pump_hpt@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (defective_btty@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (low_battery_warning@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[low_battery_warning::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1315] accept AadlEvent via quit
Q [1316] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
                and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and quit@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::quit_normal.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end AT_1.Alarm_Thread.i
