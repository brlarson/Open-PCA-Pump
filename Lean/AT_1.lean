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
P [672] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and I[[iPCA_Assertions::NO_ALARM,now]] = true
               and I[[iPCA_Assertions::NO_WARNING,now]] = true >>
S [691] assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm
Q [692] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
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
P [692] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
S [694] send alarm.itm via alarm
Q [690] << true >>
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
P [672] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and I[[iPCA_Assertions::NO_ALARM,now]] = true
               and I[[iPCA_Assertions::NO_WARNING,now]] = true >>
S [699] assign warning.itm.value := iPCA_Types::WarningType::No_Warning
Q [700] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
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
P [700] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
S [702] send warning.itm via warning
Q [698] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::go.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::md.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for md

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::md
By: reduce succession
P [712] << (max_dose_warning@now and (exists v~Item that
                                        v in I[[max_dose_warning::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (hard_limit_violation@u
                                                                and (exists v~Item that
                                                                      v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (drug_not_in_library@u
                                                                          and (exists v~Item that
                                                                                v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                   (security_fault@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                        (empty_res@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                          (low_res@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                  (priming_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [717] accept AadlEvent via max_dose_warning
Q [718] << max_dose_warning@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::md.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::md.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for md

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::md
By: reduce succession
P [718] << max_dose_warning@now >>
S [719] send new AadlEvent() via pump_at_KVO_rate
Q [720] << max_dose_warning@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::md.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::md.3.1.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for md.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::md.3.1
By: reduce succession
P [720] << max_dose_warning@now
           and (not (I[[Alarm_Thread::issued_max_dose,now]] = true)) >>
S [722] assign currentWarning := iPCA_Types::WarningType::at_max_drug_per_hour
Q [723] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::md.3.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::md.3.1.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for md.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::md.3.1
By: reduce succession
P [723] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
S [725] assign warning.itm.value := iPCA_Types::WarningType::at_max_drug_per_hour
Q [726] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
               and I[[warning::itm::value,now]] = WarningType::at_max_drug_per_hour >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::md.3.1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::md.3.1.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for md.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::md.3.1
By: reduce succession
P [726] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
               and I[[warning::itm::value,now]] = WarningType::at_max_drug_per_hour >>
S [729] send warning.itm via warning
Q [730] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::md.3.1.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::md.3.1.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for md.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::md.3.1
By: reduce succession
P [730] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
S [732] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [734] << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::md.3.1.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::md.3.1.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for md.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::md.3.1
By: reduce succession
P [734] << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >>
S [736] send log_fault.itm via log_fault
Q [737] << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::md.3.1.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::md.3.1.6

Alarm_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for md.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::md.3.1
By: reduce succession
P [737] << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >>
S [739] assign issued_max_dose := true
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::md.3.1.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bw.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for bw

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bw
By: reduce succession
P [745] << (bolus_withheld@now and (exists v~Item that
                                      v in I[[bolus_withheld::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (hard_limit_violation@u
                                                                and (exists v~Item that
                                                                      v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (drug_not_in_library@u
                                                                          and (exists v~Item that
                                                                                v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                   (security_fault@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                        (empty_res@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                          (low_res@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                  (priming_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [750] accept AadlEvent via bolus_withheld
Q [751] << bolus_withheld@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bw.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bw.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for bw

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bw
By: reduce succession
P [751] << bolus_withheld@now >>
S [752] assign currentWarning := iPCA_Types::WarningType::at_max_drug_per_hour
Q [753] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bw.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bw.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for bw

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bw
By: reduce succession
P [753] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
S [755] assign warning.itm.value := iPCA_Types::WarningType::at_max_drug_per_hour
Q [756] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
               and I[[warning::itm::value,now]] = WarningType::at_max_drug_per_hour >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bw.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bw.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for bw

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bw
By: reduce succession
P [756] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
               and I[[warning::itm::value,now]] = WarningType::at_max_drug_per_hour >>
S [759] send warning.itm via warning
Q [760] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bw.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bw.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for bw

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bw
By: reduce succession
P [760] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
S [762] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [764] << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bw.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bw.6

Alarm_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for bw

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bw
By: reduce succession
P [764] << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >>
S [766] send log_fault.itm via log_fault
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bw.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::hlv.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for hlv

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::hlv
By: reduce succession
P [771] << (hard_limit_violation@now and (exists v~Item that
                                            v in
                                           I[[hard_limit_violation::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (hard_limit_violation@u
                                                                and (exists v~Item that
                                                                      v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (drug_not_in_library@u
                                                                          and (exists v~Item that
                                                                                v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                   (security_fault@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                        (empty_res@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                          (low_res@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                  (priming_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [776] accept AadlEvent via hard_limit_violation
Q [777] << hard_limit_violation@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::hlv.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::hlv.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for hlv

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::hlv
By: reduce succession
P [777] << hard_limit_violation@now >>
S [778] assign currentWarning := iPCA_Types::WarningType::hard_limit_violated
Q [779] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::hlv.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::hlv.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for hlv

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::hlv
By: reduce succession
P [779] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated >>
S [781] assign warning.itm.value := iPCA_Types::WarningType::hard_limit_violated
Q [782] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated
               and I[[warning::itm::value,now]] = WarningType::hard_limit_violated >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::hlv.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::hlv.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for hlv

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::hlv
By: reduce succession
P [782] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated
               and I[[warning::itm::value,now]] = WarningType::hard_limit_violated >>
S [785] send warning.itm via warning
Q [786] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::hlv.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::hlv.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for hlv

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::hlv
By: reduce succession
P [786] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated >>
S [788] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [790] << I[[log_fault::itm::value::warning,now]] = WarningType::hard_limit_violated >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::hlv.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::hlv.6

Alarm_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for hlv

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::hlv
By: reduce succession
P [790] << I[[log_fault::itm::value::warning,now]] = WarningType::hard_limit_violated >>
S [792] send log_fault.itm via log_fault
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::hlv.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dnl.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for dnl

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::dnl
By: reduce succession
P [797] << (drug_not_in_library@now and (exists v~Item that
                                           v in
                                            I[[drug_not_in_library::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (hard_limit_violation@u
                                                                and (exists v~Item that
                                                                      v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (drug_not_in_library@u
                                                                          and (exists v~Item that
                                                                                v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                   (security_fault@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                        (empty_res@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                          (low_res@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                  (priming_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [802] accept AadlEvent via drug_not_in_library
Q [803] << drug_not_in_library@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::dnl.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dnl.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for dnl

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::dnl
By: reduce succession
P [803] << drug_not_in_library@now >>
S [804] assign currentWarning := iPCA_Types::WarningType::drug_not_in_library
Q [805] << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::dnl.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dnl.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for dnl

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::dnl
By: reduce succession
P [805] << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library >>
S [807] assign warning.itm.value := iPCA_Types::WarningType::drug_not_in_library
Q [808] << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library
               and I[[warning::itm::value,now]] = WarningType::drug_not_in_library >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::dnl.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dnl.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for dnl

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::dnl
By: reduce succession
P [808] << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library
               and I[[warning::itm::value,now]] = WarningType::drug_not_in_library >>
S [811] send warning.itm via warning
Q [812] << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::dnl.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dnl.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for dnl

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::dnl
By: reduce succession
P [812] << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library >>
S [814] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [816] << I[[log_fault::itm::value::warning,now]] = WarningType::drug_not_in_library >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::dnl.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dnl.6

Alarm_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for dnl

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::dnl
By: reduce succession
P [816] << I[[log_fault::itm::value::warning,now]] = WarningType::drug_not_in_library >>
S [818] send log_fault.itm via log_fault
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::dnl.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sec.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for sec

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sec
By: reduce succession
P [823] << (security_fault@now and (exists v~Item that
                                      v in I[[security_fault::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (hard_limit_violation@u
                                                                and (exists v~Item that
                                                                      v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (drug_not_in_library@u
                                                                          and (exists v~Item that
                                                                                v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                   (security_fault@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                        (empty_res@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                          (low_res@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                  (priming_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [828] accept AadlEvent via security_fault
Q [829] << security_fault@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sec.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sec.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for sec

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sec
By: reduce succession
P [829] << security_fault@now >>
S [830] assign currentWarning := iPCA_Types::WarningType::Security_Fault
Q [831] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sec.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sec.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for sec

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sec
By: reduce succession
P [831] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault >>
S [833] assign warning.itm.value := iPCA_Types::WarningType::Security_Fault
Q [834] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault
               and I[[warning::itm::value,now]] = WarningType::Security_Fault >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sec.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sec.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for sec

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sec
By: reduce succession
P [834] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault
               and I[[warning::itm::value,now]] = WarningType::Security_Fault >>
S [837] send warning.itm via warning
Q [838] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sec.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sec.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for sec

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sec
By: reduce succession
P [838] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault >>
S [840] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [842] << I[[log_fault::itm::value::warning,now]] = WarningType::Security_Fault >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sec.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sec.6

Alarm_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for sec

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sec
By: reduce succession
P [842] << I[[log_fault::itm::value::warning,now]] = WarningType::Security_Fault >>
S [844] send log_fault.itm via log_fault
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sec.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for er

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::er
By: reduce succession
P [849] << (empty_res@now and (exists v~Item that
                                 v in I[[empty_res::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (hard_limit_violation@u
                                                                and (exists v~Item that
                                                                      v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (drug_not_in_library@u
                                                                          and (exists v~Item that
                                                                                v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                   (security_fault@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                        (empty_res@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                          (low_res@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                  (priming_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [854] accept AadlEvent via empty_res
Q [855] << empty_res@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::er.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for er

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::er
By: reduce succession
P [855] << empty_res@now >>
S [856] send new AadlEvent() via stop_pumping_completely
Q [857] << empty_res@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::er.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for er

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::er
By: reduce succession
P [857] << empty_res@now >>
S [858] assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir
Q [859] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::er.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for er

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::er
By: reduce succession
P [859] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
S [861] assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir
Q [862] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir
               and I[[alarm::itm::value,now]] = AlarmType::Empty_Reservoir >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::er.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for er

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::er
By: reduce succession
P [862] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir
               and I[[alarm::itm::value,now]] = AlarmType::Empty_Reservoir >>
S [865] send alarm.itm via alarm
Q [866] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::er.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er.6

Alarm_Thread.i: <<Q5>> S6 <<Q6>> in sequential composition for er

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::er
By: reduce succession
P [866] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
S [868] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [870] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Empty_Reservoir >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::er.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er.7

Alarm_Thread.i: <<Q6>> S7 <<Q>> in sequential composition for er

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::er
By: reduce succession
P [870] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Empty_Reservoir >>
S [872] send log_fault.itm via log_fault
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::er.7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lr.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for lr

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::lr
By: reduce succession
P [877] << (low_res@now and (exists v~Item that
                               v in I[[low_res::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (hard_limit_violation@u
                                                                and (exists v~Item that
                                                                      v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (drug_not_in_library@u
                                                                          and (exists v~Item that
                                                                                v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                   (security_fault@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                        (empty_res@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                          (low_res@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                  (priming_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [882] accept AadlEvent via low_res
Q [883] << low_res@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::lr.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lr.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for lr

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::lr
By: reduce succession
P [883] << low_res@now >>
S [884] send new AadlEvent() via pump_at_KVO_rate
Q [885] << low_res@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::lr.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lr.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for lr

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::lr
By: reduce succession
P [885] << low_res@now >>
S [886] assign currentWarning := iPCA_Types::WarningType::Low_Reservoir
Q [887] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::lr.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lr.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for lr

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::lr
By: reduce succession
P [887] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir >>
S [889] assign warning.itm.value := iPCA_Types::WarningType::Low_Reservoir
Q [890] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir
               and I[[warning::itm::value,now]] = WarningType::Low_Reservoir >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::lr.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lr.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for lr

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::lr
By: reduce succession
P [890] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir
               and I[[warning::itm::value,now]] = WarningType::Low_Reservoir >>
S [893] send warning.itm via warning
Q [894] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::lr.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lr.6

Alarm_Thread.i: <<Q5>> S6 <<Q6>> in sequential composition for lr

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::lr
By: reduce succession
P [894] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir >>
S [896] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [898] << I[[log_fault::itm::value::warning,now]] = WarningType::Low_Reservoir >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::lr.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lr.7

Alarm_Thread.i: <<Q6>> S7 <<Q>> in sequential composition for lr

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::lr
By: reduce succession
P [898] << I[[log_fault::itm::value::warning,now]] = WarningType::Low_Reservoir >>
S [900] send log_fault.itm via log_fault
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::lr.7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::pf.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for pf

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::pf
By: reduce succession
P [905] << (priming_failure@now and (exists v~Item that
                                       v in I[[priming_failure::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (hard_limit_violation@u
                                                                and (exists v~Item that
                                                                      v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (drug_not_in_library@u
                                                                          and (exists v~Item that
                                                                                v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                   (security_fault@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                        (empty_res@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                          (low_res@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                  (priming_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [910] accept AadlEvent via priming_failure
Q [911] << priming_failure@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::pf.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::pf.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for pf

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::pf
By: reduce succession
P [911] << priming_failure@now >>
S [912] assign currentWarning := iPCA_Types::WarningType::Priming_Failure
Q [913] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::pf.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::pf.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for pf

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::pf
By: reduce succession
P [913] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure >>
S [915] assign warning.itm.value := iPCA_Types::WarningType::Priming_Failure
Q [916] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure
               and I[[warning::itm::value,now]] = WarningType::Priming_Failure >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::pf.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::pf.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for pf

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::pf
By: reduce succession
P [916] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure
               and I[[warning::itm::value,now]] = WarningType::Priming_Failure >>
S [919] send warning.itm via warning
Q [920] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::pf.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::pf.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for pf

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::pf
By: reduce succession
P [920] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure >>
S [922] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [924] << I[[log_fault::itm::value::warning,now]] = WarningType::Priming_Failure >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::pf.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::pf.6

Alarm_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for pf

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::pf
By: reduce succession
P [924] << I[[log_fault::itm::value::warning,now]] = WarningType::Priming_Failure >>
S [926] send log_fault.itm via log_fault
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::pf.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for ph

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ph
By: reduce succession
P [931] << (pump_hpt@now and (exists v~Item that
                                v in I[[pump_hpt::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (hard_limit_violation@u
                                                                and (exists v~Item that
                                                                      v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (drug_not_in_library@u
                                                                          and (exists v~Item that
                                                                                v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                   (security_fault@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                        (empty_res@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                          (low_res@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                  (priming_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [936] accept AadlEvent via pump_hpt
Q [937] << pump_hpt@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ph.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for ph

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ph
By: reduce succession
P [937] << pump_hpt@now >>
S [938] send new AadlEvent() via stop_pumping_completely
Q [939] << pump_hpt@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ph.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for ph

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ph
By: reduce succession
P [939] << pump_hpt@now >>
S [940] assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated
Q [941] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ph.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for ph

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ph
By: reduce succession
P [941] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
S [943] assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated
Q [944] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated
               and I[[alarm::itm::value,now]] = AlarmType::Pump_Overheated >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ph.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for ph

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ph
By: reduce succession
P [944] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated
               and I[[alarm::itm::value,now]] = AlarmType::Pump_Overheated >>
S [947] send alarm.itm via alarm
Q [948] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ph.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph.6

Alarm_Thread.i: <<Q5>> S6 <<Q6>> in sequential composition for ph

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ph
By: reduce succession
P [948] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
S [950] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [952] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Pump_Overheated >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ph.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph.7

Alarm_Thread.i: <<Q6>> S7 <<Q>> in sequential composition for ph

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ph
By: reduce succession
P [952] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Pump_Overheated >>
S [954] send log_fault.itm via log_fault
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ph.7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for d

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::d
By: reduce succession
P [959] << (defective_btty@now and (exists v~Item that
                                      v in I[[defective_btty::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (hard_limit_violation@u
                                                                and (exists v~Item that
                                                                      v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (drug_not_in_library@u
                                                                          and (exists v~Item that
                                                                                v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                   (security_fault@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                        (empty_res@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                          (low_res@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                  (priming_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [964] accept AadlEvent via defective_btty
Q [965] << defective_btty@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::d.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for d.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::d.2.1
By: reduce succession
P [965] << defective_btty@now
           and (not (I[[Alarm_Thread::issued_defective_battery,now]] = true)) >>
S [967] assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery
Q [968] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::d.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d.2.1.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for d.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::d.2.1
By: reduce succession
P [968] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery >>
S [970] assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery
Q [971] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               and I[[alarm::itm::value,now]] = AlarmType::Defective_Battery >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::d.2.1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d.2.1.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for d.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::d.2.1
By: reduce succession
P [971] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               and I[[alarm::itm::value,now]] = AlarmType::Defective_Battery >>
S [974] send alarm.itm via alarm
Q [975] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::d.2.1.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d.2.1.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for d.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::d.2.1
By: reduce succession
P [975] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery >>
S [977] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [979] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Defective_Battery >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::d.2.1.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d.2.1.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for d.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::d.2.1
By: reduce succession
P [979] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Defective_Battery >>
S [981] send log_fault.itm via log_fault
Q [982] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Defective_Battery >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::d.2.1.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d.2.1.6

Alarm_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for d.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::d.2.1
By: reduce succession
P [982] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Defective_Battery >>
S [984] assign issued_defective_battery := true
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::d.2.1.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::btlo.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for btlo

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::btlo
By: reduce succession
P [990] << (low_battery_warning@now and (exists v~Item that
                                           v in
                                            I[[low_battery_warning::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (hard_limit_violation@u
                                                                and (exists v~Item that
                                                                      v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (drug_not_in_library@u
                                                                          and (exists v~Item that
                                                                                v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                   (security_fault@u
                                                                                    and
                                                                                    (exists v~Item
                                                                                    that
                                                                                          v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                                              or
                                                                                        (empty_res@u
                                                                                              and
                                                                                             (exists
                                                                                              v~Item
                                                                                              that
                                                                                                   v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                          (low_res@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                  (priming_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [995] accept AadlEvent via low_battery_warning
Q [996] << low_battery_warning@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::btlo.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::btlo.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for btlo

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::btlo
By: reduce succession
P [996] << low_battery_warning@now >>
S [997] send new AadlEvent() via pump_at_KVO_rate
Q [998] << low_battery_warning@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::btlo.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::btlo.3.1.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for btlo.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::btlo.3.1
By: reduce succession
P [998] << low_battery_warning@now
           and (not (I[[Alarm_Thread::issued_low_battery,now]] = true)) >>
S [1000] assign currentAlarm := iPCA_Types::AlarmType::Low_Battery
Q [1001] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::btlo.3.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::btlo.3.1.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for btlo.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::btlo.3.1
By: reduce succession
P [1001] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
S [1003] assign alarm.itm.value := iPCA_Types::AlarmType::Low_Battery
Q [1004] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery
                and I[[alarm::itm::value,now]] = AlarmType::Low_Battery >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::btlo.3.1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::btlo.3.1.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for btlo.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::btlo.3.1
By: reduce succession
P [1004] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery
                and I[[alarm::itm::value,now]] = AlarmType::Low_Battery >>
S [1007] send alarm.itm via alarm
Q [1008] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::btlo.3.1.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::btlo.3.1.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for btlo.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::btlo.3.1
By: reduce succession
P [1008] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
S [1010] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1012] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Low_Battery >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::btlo.3.1.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::btlo.3.1.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for btlo.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::btlo.3.1
By: reduce succession
P [1012] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Low_Battery >>
S [1014] send log_fault.itm via log_fault
Q [1015] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Low_Battery >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::btlo.3.1.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::btlo.3.1.6

Alarm_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for btlo.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::btlo.3.1
By: reduce succession
P [1015] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Low_Battery >>
S [1017] assign issued_low_battery := true
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::btlo.3.1.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::voo.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for voo

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::voo
By: reduce succession
P [1023] << (voltage_oor@now and (exists v~Item that
                                    v in I[[voltage_oor::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1028] accept AadlEvent via voltage_oor
Q [1029] << voltage_oor@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::voo.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::voo.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for voo.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::voo.2.1
By: reduce succession
P [1029] << voltage_oor@now
            and (not (I[[Alarm_Thread::issued_voltage_oor,now]] = true)) >>
S [1031] assign currentWarning := iPCA_Types::WarningType::voltage_oor
Q [1032] << I[[Alarm_Thread::currentWarning,now]] = WarningType::voltage_oor >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::voo.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::voo.2.1.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for voo.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::voo.2.1
By: reduce succession
P [1032] << I[[Alarm_Thread::currentWarning,now]] = WarningType::voltage_oor >>
S [1034] assign warning.itm.value := iPCA_Types::WarningType::voltage_oor
Q [1035] << I[[Alarm_Thread::currentWarning,now]] = WarningType::voltage_oor
                and I[[warning::itm::value,now]] = WarningType::voltage_oor >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::voo.2.1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::voo.2.1.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for voo.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::voo.2.1
By: reduce succession
P [1035] << I[[Alarm_Thread::currentWarning,now]] = WarningType::voltage_oor
                and I[[warning::itm::value,now]] = WarningType::voltage_oor >>
S [1038] send warning.itm via warning
Q [1039] << I[[Alarm_Thread::currentWarning,now]] = WarningType::voltage_oor >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::voo.2.1.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::voo.2.1.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for voo.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::voo.2.1
By: reduce succession
P [1039] << I[[Alarm_Thread::currentWarning,now]] = WarningType::voltage_oor >>
S [1041] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1043] << I[[log_fault::itm::value::warning,now]] = WarningType::voltage_oor >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::voo.2.1.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::voo.2.1.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for voo.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::voo.2.1
By: reduce succession
P [1043] << I[[log_fault::itm::value::warning,now]] = WarningType::voltage_oor >>
S [1045] send log_fault.itm via log_fault
Q [1046] << I[[log_fault::itm::value::warning,now]] = WarningType::voltage_oor >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::voo.2.1.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::voo.2.1.6

Alarm_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for voo.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::voo.2.1
By: reduce succession
P [1046] << I[[log_fault::itm::value::warning,now]] = WarningType::voltage_oor >>
S [1048] assign issued_voltage_oor := true
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::voo.2.1.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::psf.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for psf

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::psf
By: reduce succession
P [1054] << (supply_failure@now and (exists v~Item that
                                       v in I[[supply_failure::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1059] accept AadlEvent via supply_failure
Q [1060] << supply_failure@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::psf.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::psf.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for psf.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::psf.2.1
By: reduce succession
P [1060] << supply_failure@now
            and (not (I[[Alarm_Thread::issued_supply_failure,now]] = true)) >>
S [1062] assign currentAlarm := iPCA_Types::AlarmType::Power_Supply_Failure
Q [1063] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Power_Supply_Failure >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::psf.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::psf.2.1.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for psf.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::psf.2.1
By: reduce succession
P [1063] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Power_Supply_Failure >>
S [1065] assign alarm.itm.value := iPCA_Types::AlarmType::Power_Supply_Failure
Q [1066] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Power_Supply_Failure
                and I[[alarm::itm::value,now]] = AlarmType::Power_Supply_Failure >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::psf.2.1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::psf.2.1.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for psf.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::psf.2.1
By: reduce succession
P [1066] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Power_Supply_Failure
                and I[[alarm::itm::value,now]] = AlarmType::Power_Supply_Failure >>
S [1069] send alarm.itm via alarm
Q [1070] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Power_Supply_Failure >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::psf.2.1.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::psf.2.1.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for psf.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::psf.2.1
By: reduce succession
P [1070] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Power_Supply_Failure >>
S [1072] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1074] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Power_Supply_Failure >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::psf.2.1.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::psf.2.1.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for psf.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::psf.2.1
By: reduce succession
P [1074] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Power_Supply_Failure >>
S [1076] send log_fault.itm via log_fault
Q [1077] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Power_Supply_Failure >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::psf.2.1.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::psf.2.1.6

Alarm_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for psf.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::psf.2.1
By: reduce succession
P [1077] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Power_Supply_Failure >>
S [1079] assign issued_supply_failure := true
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::psf.2.1.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bbu.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for bbu

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bbu
By: reduce succession
P [1085] << (battery_backup@now and (exists v~Item that
                                       v in I[[battery_backup::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1090] accept AadlEvent via battery_backup
Q [1091] << battery_backup@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bbu.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bbu.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for bbu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bbu.2.1
By: reduce succession
P [1091] << battery_backup@now
            and (not (I[[Alarm_Thread::issued_battery_backup,now]] = true)) >>
S [1093] assign currentWarning := iPCA_Types::WarningType::Battery_Backup
Q [1094] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Battery_Backup >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bbu.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bbu.2.1.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for bbu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bbu.2.1
By: reduce succession
P [1094] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Battery_Backup >>
S [1096] assign warning.itm.value := iPCA_Types::WarningType::Battery_Backup
Q [1097] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Battery_Backup
                and I[[warning::itm::value,now]] = WarningType::Battery_Backup >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bbu.2.1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bbu.2.1.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for bbu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bbu.2.1
By: reduce succession
P [1097] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Battery_Backup
                and I[[warning::itm::value,now]] = WarningType::Battery_Backup >>
S [1100] send warning.itm via warning
Q [1101] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Battery_Backup >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bbu.2.1.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bbu.2.1.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for bbu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bbu.2.1
By: reduce succession
P [1101] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Battery_Backup >>
S [1103] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1105] << I[[log_fault::itm::value::warning,now]] = WarningType::Battery_Backup >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bbu.2.1.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bbu.2.1.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for bbu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bbu.2.1
By: reduce succession
P [1105] << I[[log_fault::itm::value::warning,now]] = WarningType::Battery_Backup >>
S [1107] send log_fault.itm via log_fault
Q [1108] << I[[log_fault::itm::value::warning,now]] = WarningType::Battery_Backup >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bbu.2.1.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bbu.2.1.6

Alarm_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for bbu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bbu.2.1
By: reduce succession
P [1108] << I[[log_fault::itm::value::warning,now]] = WarningType::Battery_Backup >>
S [1110] assign issued_battery_backup := true
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bbu.2.1.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::np.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for np

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::np
By: reduce succession
P [1116] << (no_power@now and (exists v~Item that
                                 v in I[[no_power::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1121] accept AadlEvent via no_power
Q [1122] << no_power@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::np.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::np.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for np

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::np
By: reduce succession
P [1122] << no_power@now >>
S [1123] send new AadlEvent() via stop_pumping_completely
Q [1124] << no_power@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::np.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::uso.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for uso

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::uso
By: reduce succession
P [1129] << (upstream_occlusion@now and (exists v~Item that
                                           v in
                                             I[[upstream_occlusion::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1134] accept AadlEvent via upstream_occlusion
Q [1135] << upstream_occlusion@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::uso.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::uso.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for uso

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::uso
By: reduce succession
P [1135] << upstream_occlusion@now >>
S [1136] send new AadlEvent() via stop_pumping_completely
Q [1137] << upstream_occlusion@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::uso.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::uso.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for uso

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::uso
By: reduce succession
P [1137] << upstream_occlusion@now >>
S [1138] assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion
Q [1139] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::uso.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::uso.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for uso

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::uso
By: reduce succession
P [1139] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion >>
S [1141] assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion
Q [1142] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
                and I[[alarm::itm::value,now]] = AlarmType::upstream_occlusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::uso.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::uso.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for uso

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::uso
By: reduce succession
P [1142] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
                and I[[alarm::itm::value,now]] = AlarmType::upstream_occlusion >>
S [1145] send alarm.itm via alarm
Q [1146] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::uso.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::uso.6

Alarm_Thread.i: <<Q5>> S6 <<Q6>> in sequential composition for uso

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::uso
By: reduce succession
P [1146] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion >>
S [1148] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1150] << I[[log_fault::itm::value::alarm,now]] = AlarmType::upstream_occlusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::uso.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::uso.7

Alarm_Thread.i: <<Q6>> S7 <<Q>> in sequential composition for uso

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::uso
By: reduce succession
P [1150] << I[[log_fault::itm::value::alarm,now]] = AlarmType::upstream_occlusion >>
S [1152] send log_fault.itm via log_fault
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::uso.7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dso.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for dso

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::dso
By: reduce succession
P [1157] << (downstream_occlusion@now and (exists v~Item that
                                             v in
                                           I[[downstream_occlusion::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1162] accept AadlEvent via downstream_occlusion
Q [1163] << downstream_occlusion@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::dso.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dso.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for dso

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::dso
By: reduce succession
P [1163] << downstream_occlusion@now >>
S [1164] send new AadlEvent() via stop_pumping_completely
Q [1165] << downstream_occlusion@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::dso.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dso.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for dso

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::dso
By: reduce succession
P [1165] << downstream_occlusion@now >>
S [1166] assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion
Q [1167] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::dso.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dso.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for dso

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::dso
By: reduce succession
P [1167] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
S [1169] assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion
Q [1170] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion
                and I[[alarm::itm::value,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::dso.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dso.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for dso

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::dso
By: reduce succession
P [1170] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion
                and I[[alarm::itm::value,now]] = AlarmType::downstream_occlusion >>
S [1173] send alarm.itm via alarm
Q [1174] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::dso.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dso.6

Alarm_Thread.i: <<Q5>> S6 <<Q6>> in sequential composition for dso

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::dso
By: reduce succession
P [1174] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
S [1176] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1178] << I[[log_fault::itm::value::alarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::dso.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dso.7

Alarm_Thread.i: <<Q6>> S7 <<Q>> in sequential composition for dso

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::dso
By: reduce succession
P [1178] << I[[log_fault::itm::value::alarm,now]] = AlarmType::downstream_occlusion >>
S [1180] send log_fault.itm via log_fault
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::dso.7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bub.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for bub

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bub
By: reduce succession
P [1185] << (bubble@now and (exists v~Item that
                               v in I[[bubble::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1190] accept AadlEvent via bubble
Q [1191] << bubble@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bub.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bub.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for bub

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bub
By: reduce succession
P [1191] << bubble@now >>
S [1192] send new AadlEvent() via stop_pumping_completely
Q [1193] << bubble@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bub.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bub.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for bub

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bub
By: reduce succession
P [1193] << bubble@now >>
S [1194] assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line
Q [1195] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bub.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bub.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for bub

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bub
By: reduce succession
P [1195] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
S [1197] assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line
Q [1198] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line
                and I[[alarm::itm::value,now]] = AlarmType::Air_In_Line >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bub.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bub.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for bub

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bub
By: reduce succession
P [1198] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line
                and I[[alarm::itm::value,now]] = AlarmType::Air_In_Line >>
S [1201] send alarm.itm via alarm
Q [1202] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bub.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bub.6

Alarm_Thread.i: <<Q5>> S6 <<Q6>> in sequential composition for bub

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bub
By: reduce succession
P [1202] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
S [1204] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1206] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Air_In_Line >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bub.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bub.7

Alarm_Thread.i: <<Q6>> S7 <<Q>> in sequential composition for bub

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bub
By: reduce succession
P [1206] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Air_In_Line >>
S [1208] send log_fault.itm via log_fault
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bub.7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::door.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for door

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::door
By: reduce succession
P [1213] << (door_opened@now and (exists v~Item that
                                    v in I[[door_opened::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1218] accept AadlEvent via door_opened
Q [1219] << door_opened@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::door.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::door.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for door.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::door.2.1
By: reduce succession
P [1219] << door_opened@now
            and (not (I[[pumping_mode::itm::value,now]] = PumpingMode::Off)) >>
S [1221] assign currentAlarm := iPCA_Types::AlarmType::Open_Door
Q [1222] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Open_Door >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::door.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::door.2.1.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for door.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::door.2.1
By: reduce succession
P [1222] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Open_Door >>
S [1224] assign alarm.itm.value := iPCA_Types::AlarmType::Open_Door
Q [1225] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Open_Door
                and I[[alarm::itm::value,now]] = AlarmType::Open_Door >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::door.2.1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::door.2.1.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for door.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::door.2.1
By: reduce succession
P [1225] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Open_Door
                and I[[alarm::itm::value,now]] = AlarmType::Open_Door >>
S [1228] send alarm.itm via alarm
Q [1229] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Open_Door >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::door.2.1.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::door.2.1.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for door.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::door.2.1
By: reduce succession
P [1229] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Open_Door >>
S [1231] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1233] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Open_Door >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::door.2.1.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::door.2.1.5

Alarm_Thread.i: <<Q4>> S5 <<Q>> in sequential composition for door.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::door.2.1
By: reduce succession
P [1233] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Open_Door >>
S [1235] send log_fault.itm via log_fault
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::door.2.1.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ass.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for ass

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ass
By: reduce succession
P [1241] << (alert_stop_start@now and (exists v~Item that
                                         v in I[[alert_stop_start::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1246] accept AadlEvent via alert_stop_start
Q [1247] << alert_stop_start@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ass.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ass.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for ass

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ass
By: reduce succession
P [1247] << alert_stop_start@now >>
S [1248] send new AadlEvent() via stop_pumping_completely
Q [1249] << alert_stop_start@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ass.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ass.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for ass

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ass
By: reduce succession
P [1249] << alert_stop_start@now >>
S [1250] assign currentAlarm := iPCA_Types::AlarmType::Alert_Stop_Start
Q [1251] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ass.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ass.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for ass

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ass
By: reduce succession
P [1251] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start >>
S [1253] assign alarm.itm.value := iPCA_Types::AlarmType::Alert_Stop_Start
Q [1254] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start
                and I[[alarm::itm::value,now]] = AlarmType::Alert_Stop_Start >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ass.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ass.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for ass

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ass
By: reduce succession
P [1254] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start
                and I[[alarm::itm::value,now]] = AlarmType::Alert_Stop_Start >>
S [1257] send alarm.itm via alarm
Q [1258] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ass.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ass.6

Alarm_Thread.i: <<Q5>> S6 <<Q6>> in sequential composition for ass

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ass
By: reduce succession
P [1258] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start >>
S [1260] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1262] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Alert_Stop_Start >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ass.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ass.7

Alarm_Thread.i: <<Q6>> S7 <<Q>> in sequential composition for ass

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::ass
By: reduce succession
P [1262] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Alert_Stop_Start >>
S [1264] send log_fault.itm via log_fault
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::ass.7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lp.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for lp

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::lp
By: reduce succession
P [1269] << (long_pause@now and (exists v~Item that
                                   v in I[[long_pause::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1274] accept AadlEvent via long_pause
Q [1275] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::lp.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lp.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for lp

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::lp
By: reduce succession
P [1275] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1276] assign currentWarning := iPCA_Types::WarningType::Long_Pause
Q [1277] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::lp.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lp.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for lp

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::lp
By: reduce succession
P [1277] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1279] assign warning.itm.value := iPCA_Types::WarningType::Long_Pause
Q [1280] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause
                and I[[warning::itm::value,now]] = WarningType::Long_Pause
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::lp.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lp.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for lp

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::lp
By: reduce succession
P [1280] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause
                and I[[warning::itm::value,now]] = WarningType::Long_Pause
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1283] send warning.itm via warning
Q [1284] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::lp.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lp.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for lp

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::lp
By: reduce succession
P [1284] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1286] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1288] << I[[log_fault::itm::value::warning,now]] = WarningType::Long_Pause
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::lp.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lp.6

Alarm_Thread.i: <<Q5>> S6 <<Q6>> in sequential composition for lp

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::lp
By: reduce succession
P [1288] << I[[log_fault::itm::value::warning,now]] = WarningType::Long_Pause
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1290] send log_fault.itm via log_fault
Q [1291] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::lp.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lp.7.1

Alarm_Thread.i: <<P and B>> S <<Q>> for if in lp.7

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::lp.7
By: reduce if
P [1291] << (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
            and (not (I[[pumping_mode::itm::value,now]] = PumpingMode::Off)) >>
S [1292] send new AadlEvent() via pump_at_KVO_rate
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::lp.7.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::baso.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for baso

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::baso
By: reduce succession
P [1297] << (basal_overinfusion@now and (exists v~Item that
                                           v in
                                             I[[basal_overinfusion::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1302] accept AadlEvent via basal_overinfusion
Q [1303] << basal_overinfusion@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::baso.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::baso.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for baso

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::baso
By: reduce succession
P [1303] << basal_overinfusion@now >>
S [1304] send new AadlEvent() via pump_at_KVO_rate
Q [1305] << basal_overinfusion@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::baso.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::baso.3.1.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for baso.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::baso.3.1
By: reduce succession
P [1305] << basal_overinfusion@now
            and (not (I[[Alarm_Thread::issued_basal_over,now]] = true)) >>
S [1307] assign currentAlarm := iPCA_Types::AlarmType::basal_overinfusion
Q [1308] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::baso.3.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::baso.3.1.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for baso.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::baso.3.1
By: reduce succession
P [1308] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion >>
S [1310] assign alarm.itm.value := iPCA_Types::AlarmType::basal_overinfusion
Q [1311] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion
                and I[[alarm::itm::value,now]] = AlarmType::basal_overinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::baso.3.1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::baso.3.1.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for baso.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::baso.3.1
By: reduce succession
P [1311] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion
                and I[[alarm::itm::value,now]] = AlarmType::basal_overinfusion >>
S [1314] send alarm.itm via alarm
Q [1315] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::baso.3.1.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::baso.3.1.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for baso.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::baso.3.1
By: reduce succession
P [1315] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion >>
S [1317] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1319] << I[[log_fault::itm::value::alarm,now]] = AlarmType::basal_overinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::baso.3.1.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::baso.3.1.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for baso.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::baso.3.1
By: reduce succession
P [1319] << I[[log_fault::itm::value::alarm,now]] = AlarmType::basal_overinfusion >>
S [1321] send log_fault.itm via log_fault
Q [1322] << I[[log_fault::itm::value::alarm,now]] = AlarmType::basal_overinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::baso.3.1.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::baso.3.1.6

Alarm_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for baso.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::baso.3.1
By: reduce succession
P [1322] << I[[log_fault::itm::value::alarm,now]] = AlarmType::basal_overinfusion >>
S [1324] assign issued_basal_over := true
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::baso.3.1.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolo.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for bolo

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bolo
By: reduce succession
P [1330] << (bolus_overinfusion@now and (exists v~Item that
                                           v in
                                             I[[bolus_overinfusion::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1335] accept AadlEvent via bolus_overinfusion
Q [1336] << bolus_overinfusion@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bolo.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolo.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for bolo

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bolo
By: reduce succession
P [1336] << bolus_overinfusion@now >>
S [1337] send new AadlEvent() via pump_at_KVO_rate
Q [1338] << bolus_overinfusion@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bolo.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolo.3.1.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for bolo.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bolo.3.1
By: reduce succession
P [1338] << bolus_overinfusion@now
            and (not (I[[Alarm_Thread::issued_bolus_over,now]] = true)) >>
S [1340] assign currentAlarm := iPCA_Types::AlarmType::bolus_overinfusion
Q [1341] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bolo.3.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolo.3.1.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for bolo.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bolo.3.1
By: reduce succession
P [1341] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion >>
S [1343] assign alarm.itm.value := iPCA_Types::AlarmType::bolus_overinfusion
Q [1344] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion
                and I[[alarm::itm::value,now]] = AlarmType::bolus_overinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bolo.3.1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolo.3.1.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for bolo.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bolo.3.1
By: reduce succession
P [1344] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion
                and I[[alarm::itm::value,now]] = AlarmType::bolus_overinfusion >>
S [1347] send alarm.itm via alarm
Q [1348] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bolo.3.1.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolo.3.1.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for bolo.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bolo.3.1
By: reduce succession
P [1348] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion >>
S [1350] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1352] << I[[log_fault::itm::value::alarm,now]] = AlarmType::bolus_overinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bolo.3.1.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolo.3.1.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for bolo.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bolo.3.1
By: reduce succession
P [1352] << I[[log_fault::itm::value::alarm,now]] = AlarmType::bolus_overinfusion >>
S [1354] send log_fault.itm via log_fault
Q [1355] << I[[log_fault::itm::value::alarm,now]] = AlarmType::bolus_overinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bolo.3.1.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolo.3.1.6

Alarm_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for bolo.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bolo.3.1
By: reduce succession
P [1355] << I[[log_fault::itm::value::alarm,now]] = AlarmType::bolus_overinfusion >>
S [1357] assign issued_bolus_over := true
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bolo.3.1.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbo.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for sbo

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sbo
By: reduce succession
P [1363] << (square_bolus_overinfusion@now and (exists v~Item that
                                                  v in
                                      I[[square_bolus_overinfusion::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1368] accept AadlEvent via square_bolus_overinfusion
Q [1369] << square_bolus_overinfusion@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sbo.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbo.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for sbo

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sbo
By: reduce succession
P [1369] << square_bolus_overinfusion@now >>
S [1370] send new AadlEvent() via pump_at_KVO_rate
Q [1371] << square_bolus_overinfusion@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sbo.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbo.3.1.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for sbo.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sbo.3.1
By: reduce succession
P [1371] << square_bolus_overinfusion@now
            and (not (I[[Alarm_Thread::issued_square_bolus_over,now]] = true)) >>
S [1373] assign currentAlarm := iPCA_Types::AlarmType::square_bolus_overinfusion
Q [1374] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sbo.3.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbo.3.1.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for sbo.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sbo.3.1
By: reduce succession
P [1374] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion >>
S [1376] assign alarm.itm.value := iPCA_Types::AlarmType::square_bolus_overinfusion
Q [1377] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion
                and I[[alarm::itm::value,now]] = AlarmType::square_bolus_overinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sbo.3.1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbo.3.1.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for sbo.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sbo.3.1
By: reduce succession
P [1377] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion
                and I[[alarm::itm::value,now]] = AlarmType::square_bolus_overinfusion >>
S [1380] send alarm.itm via alarm
Q [1381] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sbo.3.1.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbo.3.1.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for sbo.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sbo.3.1
By: reduce succession
P [1381] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion >>
S [1383] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1385] << I[[log_fault::itm::value::alarm,now]] = AlarmType::square_bolus_overinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sbo.3.1.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbo.3.1.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for sbo.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sbo.3.1
By: reduce succession
P [1385] << I[[log_fault::itm::value::alarm,now]] = AlarmType::square_bolus_overinfusion >>
S [1387] send log_fault.itm via log_fault
Q [1388] << I[[log_fault::itm::value::alarm,now]] = AlarmType::square_bolus_overinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sbo.3.1.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbo.3.1.6

Alarm_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for sbo.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sbo.3.1
By: reduce succession
P [1388] << I[[log_fault::itm::value::alarm,now]] = AlarmType::square_bolus_overinfusion >>
S [1390] assign issued_square_bolus_over := true
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sbo.3.1.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::basu.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for basu

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::basu
By: reduce succession
P [1396] << (basal_underinfusion@now and (exists v~Item that
                                            v in
                                            I[[basal_underinfusion::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1401] accept AadlEvent via basal_underinfusion
Q [1402] << basal_underinfusion@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::basu.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::basu.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for basu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::basu.2.1
By: reduce succession
P [1402] << basal_underinfusion@now
            and (not (I[[Alarm_Thread::issued_basal_under,now]] = true)) >>
S [1404] assign currentWarning := iPCA_Types::WarningType::basal_underinfusion
Q [1405] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::basu.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::basu.2.1.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for basu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::basu.2.1
By: reduce succession
P [1405] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion >>
S [1407] assign warning.itm.value := iPCA_Types::WarningType::basal_underinfusion
Q [1408] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion
                and I[[warning::itm::value,now]] = WarningType::basal_underinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::basu.2.1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::basu.2.1.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for basu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::basu.2.1
By: reduce succession
P [1408] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion
                and I[[warning::itm::value,now]] = WarningType::basal_underinfusion >>
S [1411] send warning.itm via warning
Q [1412] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::basu.2.1.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::basu.2.1.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for basu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::basu.2.1
By: reduce succession
P [1412] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion >>
S [1414] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1416] << I[[log_fault::itm::value::warning,now]] = WarningType::basal_underinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::basu.2.1.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::basu.2.1.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for basu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::basu.2.1
By: reduce succession
P [1416] << I[[log_fault::itm::value::warning,now]] = WarningType::basal_underinfusion >>
S [1418] send log_fault.itm via log_fault
Q [1419] << I[[log_fault::itm::value::warning,now]] = WarningType::basal_underinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::basu.2.1.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::basu.2.1.6

Alarm_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for basu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::basu.2.1
By: reduce succession
P [1419] << I[[log_fault::itm::value::warning,now]] = WarningType::basal_underinfusion >>
S [1421] assign issued_basal_under := true
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::basu.2.1.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolu.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for bolu

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bolu
By: reduce succession
P [1427] << (bolus_underinfusion@now and (exists v~Item that
                                            v in
                                            I[[bolus_underinfusion::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1432] accept AadlEvent via bolus_underinfusion
Q [1433] << bolus_underinfusion@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bolu.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolu.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for bolu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bolu.2.1
By: reduce succession
P [1433] << bolus_underinfusion@now
            and (not (I[[Alarm_Thread::issued_bolus_under,now]] = true)) >>
S [1435] assign currentWarning := iPCA_Types::WarningType::bolus_underinfusion
Q [1436] << I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bolu.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolu.2.1.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for bolu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bolu.2.1
By: reduce succession
P [1436] << I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion >>
S [1438] assign warning.itm.value := iPCA_Types::WarningType::bolus_underinfusion
Q [1439] << I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion
                and I[[warning::itm::value,now]] = WarningType::bolus_underinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bolu.2.1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolu.2.1.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for bolu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bolu.2.1
By: reduce succession
P [1439] << I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion
                and I[[warning::itm::value,now]] = WarningType::bolus_underinfusion >>
S [1442] send warning.itm via warning
Q [1443] << I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bolu.2.1.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolu.2.1.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for bolu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bolu.2.1
By: reduce succession
P [1443] << I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion >>
S [1445] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1447] << I[[log_fault::itm::value::warning,now]] = WarningType::bolus_underinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bolu.2.1.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolu.2.1.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for bolu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bolu.2.1
By: reduce succession
P [1447] << I[[log_fault::itm::value::warning,now]] = WarningType::bolus_underinfusion >>
S [1449] send log_fault.itm via log_fault
Q [1450] << I[[log_fault::itm::value::warning,now]] = WarningType::bolus_underinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bolu.2.1.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolu.2.1.6

Alarm_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for bolu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::bolu.2.1
By: reduce succession
P [1450] << I[[log_fault::itm::value::warning,now]] = WarningType::bolus_underinfusion >>
S [1452] assign issued_bolus_under := true
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::bolu.2.1.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbu.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for sbu

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sbu
By: reduce succession
P [1458] << (square_bolus_underinfusion@now and (exists v~Item that
                  v in I[[square_bolus_underinfusion::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1463] accept AadlEvent via square_bolus_underinfusion
Q [1464] << square_bolus_underinfusion@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sbu.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbu.2.1.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for sbu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sbu.2.1
By: reduce succession
P [1464] << square_bolus_underinfusion@now
            and (not (I[[Alarm_Thread::issued_square_bolus_under,now]] = true)) >>
S [1466] assign currentWarning := iPCA_Types::WarningType::square_bolus_underinfusion
Q [1467] << I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sbu.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbu.2.1.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for sbu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sbu.2.1
By: reduce succession
P [1467] << I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion >>
S [1469] assign warning.itm.value := iPCA_Types::WarningType::square_bolus_underinfusion
Q [1470] << I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion
                and I[[warning::itm::value,now]] = WarningType::square_bolus_underinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sbu.2.1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbu.2.1.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for sbu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sbu.2.1
By: reduce succession
P [1470] << I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion
                and I[[warning::itm::value,now]] = WarningType::square_bolus_underinfusion >>
S [1473] send warning.itm via warning
Q [1474] << I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sbu.2.1.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbu.2.1.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for sbu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sbu.2.1
By: reduce succession
P [1474] << I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion >>
S [1476] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1478] << I[[log_fault::itm::value::warning,now]] = WarningType::square_bolus_underinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sbu.2.1.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbu.2.1.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for sbu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sbu.2.1
By: reduce succession
P [1478] << I[[log_fault::itm::value::warning,now]] = WarningType::square_bolus_underinfusion >>
S [1480] send log_fault.itm via log_fault
Q [1481] << I[[log_fault::itm::value::warning,now]] = WarningType::square_bolus_underinfusion >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sbu.2.1.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbu.2.1.6

Alarm_Thread.i: <<Q5>> S6 <<Q>> in sequential composition for sbu.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::sbu.2.1
By: reduce succession
P [1481] << I[[log_fault::itm::value::warning,now]] = WarningType::square_bolus_underinfusion >>
S [1483] assign issued_square_bolus_under := true
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::sbu.2.1.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for reset

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::reset
By: reduce succession
P [1489] << (cp_reset_alarm@now and (exists v~Item that
                                       v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1494] accept AadlEvent via cp_reset_alarm
Q [677] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::reset.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::stop.1

Alarm_Thread.i: <<P>> S1 <<Q>> in sequential composition for stop

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::stop
By: reduce succession
P [1499] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1504] accept AadlEvent via stop_button_pressed
Q [677] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::stop.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for clear

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::clear
By: reduce succession
P [1509] << true >>
S [1513] assign currentAlarm := iPCA_Types::AlarmType::No_Alarm
Q [1514] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::clear.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear.2

Alarm_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for clear

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::clear
By: reduce succession
P [1514] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm >>
S [1516] assign currentWarning := iPCA_Types::WarningType::No_Warning
Q [1517] << I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::clear.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear.3

Alarm_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for clear

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::clear
By: reduce succession
P [1517] << I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
S [1519] assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm
Q [1520] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::clear.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear.4

Alarm_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for clear

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::clear
By: reduce succession
P [1520] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
S [1522] send alarm.itm via alarm
Q [1523] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::clear.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear.5

Alarm_Thread.i: <<Q4>> S5 <<Q5>> in sequential composition for clear

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::clear
By: reduce succession
P [1523] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
S [1525] assign warning.itm.value := iPCA_Types::WarningType::No_Warning
Q [1526] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::clear.5`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear.6

Alarm_Thread.i: <<Q5>> S6 <<Q6>> in sequential composition for clear

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::clear
By: reduce succession
P [1526] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
S [1528] send warning.itm via warning
Q [1529] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::clear.6`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear.7

Alarm_Thread.i: <<Q6>> S7 <<Q7>> in sequential composition for clear

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::clear
By: reduce succession
P [1529] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
S [1531] assign issued_max_dose := false
Q [1532] << I[[Alarm_Thread::issued_max_dose,now]] = false >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::clear.7`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear.8

Alarm_Thread.i: <<Q7>> S8 <<Q8>> in sequential composition for clear

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::clear
By: reduce succession
P [1532] << I[[Alarm_Thread::issued_max_dose,now]] = false >>
S [1533] assign issued_defective_battery := false
Q [1534] << I[[Alarm_Thread::issued_defective_battery,now]] = false >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::clear.8`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear.9

Alarm_Thread.i: <<Q8>> S9 <<Q9>> in sequential composition for clear

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::clear
By: reduce succession
P [1534] << I[[Alarm_Thread::issued_defective_battery,now]] = false >>
S [1536] assign issued_low_battery := false
Q [1537] << I[[Alarm_Thread::issued_low_battery,now]] = false >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::clear.9`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear.10

Alarm_Thread.i: <<Q9>> S10 <<Q10>> in sequential composition for clear

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::clear
By: reduce succession
P [1537] << I[[Alarm_Thread::issued_low_battery,now]] = false >>
S [1539] assign issued_voltage_oor := false
Q [1540] << I[[Alarm_Thread::issued_voltage_oor,now]] = false >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::clear.10`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear.11

Alarm_Thread.i: <<Q10>> S11 <<Q11>> in sequential composition for clear

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::clear
By: reduce succession
P [1540] << I[[Alarm_Thread::issued_voltage_oor,now]] = false >>
S [1542] assign issued_supply_failure := false
Q [1543] << I[[Alarm_Thread::issued_supply_failure,now]] = false >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::clear.11`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear.12

Alarm_Thread.i: <<Q11>> S12 <<Q12>> in sequential composition for clear

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::clear
By: reduce succession
P [1543] << I[[Alarm_Thread::issued_supply_failure,now]] = false >>
S [1545] assign issued_battery_backup := false
Q [1546] << I[[Alarm_Thread::issued_battery_backup,now]] = false >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::clear.12`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear.13

Alarm_Thread.i: <<Q12>> S13 <<Q13>> in sequential composition for clear

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::clear
By: reduce succession
P [1546] << I[[Alarm_Thread::issued_battery_backup,now]] = false >>
S [1548] assign issued_basal_over := false
Q [1549] << I[[Alarm_Thread::issued_basal_over,now]] = false >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::clear.13`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear.14

Alarm_Thread.i: <<Q13>> S14 <<Q14>> in sequential composition for clear

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::clear
By: reduce succession
P [1549] << I[[Alarm_Thread::issued_basal_over,now]] = false >>
S [1551] assign issued_bolus_over := false
Q [1552] << I[[Alarm_Thread::issued_bolus_over,now]] = false >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::clear.14`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear.15

Alarm_Thread.i: <<Q14>> S15 <<Q15>> in sequential composition for clear

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::clear
By: reduce succession
P [1552] << I[[Alarm_Thread::issued_bolus_over,now]] = false >>
S [1554] assign issued_square_bolus_over := false
Q [1555] << I[[Alarm_Thread::issued_square_bolus_over,now]] = false >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::clear.15`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear.16

Alarm_Thread.i: <<Q15>> S16 <<Q16>> in sequential composition for clear

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::clear
By: reduce succession
P [1555] << I[[Alarm_Thread::issued_square_bolus_over,now]] = false >>
S [1557] assign issued_basal_under := false
Q [1558] << I[[Alarm_Thread::issued_basal_under,now]] = false >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::clear.16`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear.17

Alarm_Thread.i: <<Q16>> S17 <<Q17>> in sequential composition for clear

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::clear
By: reduce succession
P [1558] << I[[Alarm_Thread::issued_basal_under,now]] = false >>
S [1560] assign issued_bolus_under := false
Q [1561] << I[[Alarm_Thread::issued_bolus_under,now]] = false >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::clear.17`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear.18

Alarm_Thread.i: <<Q17>> S18 <<Q>> in sequential composition for clear

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::clear
By: reduce succession
P [1561] << I[[Alarm_Thread::issued_bolus_under,now]] = false >>
S [1563] assign issued_square_bolus_under := false
Q [676] << true >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::clear.18`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::quit_normal.1

Alarm_Thread.i: <<P>> S1 <<Q1>> in sequential composition for quit_normal

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Thread.i::quit_normal
By: reduce succession
P [1568] << (quit@now and (exists v~Item that
                             v in I[[quit::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(normal) ., now are
                   not ((max_dose_warning@u and (exists v~Item that
                         v in I[[max_dose_warning::incomingBuffer::elements,u]]))
                             or (bolus_withheld@u and (exists v~Item that
                                   v in I[[bolus_withheld::incomingBuffer::elements,u]]))
                                       or (hard_limit_violation@u and (exists v~Item that
                                             v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                 or (drug_not_in_library@u and (exists v~Item that
                                                       v in
                                              I[[drug_not_in_library::incomingBuffer::elements,u]]))
                                                           or
                                                           (security_fault@u and (exists v~Item that
                                                                 v in
                                                   I[[security_fault::incomingBuffer::elements,u]]))
                                                                     or
                                                                     (empty_res@u
                                                                     and (exists v~Item that
                                                                           v in
                                                        I[[empty_res::incomingBuffer::elements,u]]))
                                                                               or
                                                                               (low_res@u
                                                                               and
                                                                               (exists v~Item that
                                                                                     v in
                                                          I[[low_res::incomingBuffer::elements,u]]))
                                                                                         or
                                                                                  (priming_failure@u
                                                                                         and
                                                                                         (exists
                                                                                         v~Item that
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
                                                                                      (voltage_oor@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[voltage_oor::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (supply_failure@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[supply_failure::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (battery_backup@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[battery_backup::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                         (no_power@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                         I[[no_power::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (upstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                             (downstream_occlusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                           (bubble@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                      (door_opened@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                      I[[door_opened::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                 (alert_stop_start@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[alert_stop_start::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                       (long_pause@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                       I[[long_pause::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (basal_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[basal_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                               (bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                               I[[bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                        (square_bolus_overinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                        I[[square_bolus_overinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (basal_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[basal_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                       (square_bolus_underinfusion@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                       I[[square_bolus_underinfusion::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                              (stop_button_pressed@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                                                  or
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1573] accept AadlEvent via quit
Q [1574] << quit@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::quit_normal.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end AT_1.Alarm_Thread.i
