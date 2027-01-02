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
P [674] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and I[[iPCA_Assertions::NO_ALARM,now]] = true
               and I[[iPCA_Assertions::NO_WARNING,now]] = true >>
S [693] assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm
Q [694] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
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
P [694] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
S [696] send alarm.itm via alarm
Q [692] << true >>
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
P [674] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and I[[iPCA_Assertions::NO_ALARM,now]] = true
               and I[[iPCA_Assertions::NO_WARNING,now]] = true >>
S [701] assign warning.itm.value := iPCA_Types::WarningType::No_Warning
Q [702] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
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
P [702] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
S [704] send warning.itm via warning
Q [700] << true >>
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
P [714] << (max_dose_warning@now and (exists v~Item that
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
S [719] accept AadlEvent via max_dose_warning
Q [720] << max_dose_warning@now >>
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
P [720] << max_dose_warning@now >>
S [721] send new AadlEvent() via pump_at_KVO_rate
Q [722] << max_dose_warning@now >>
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
P [722] << max_dose_warning@now
           and (not (I[[Alarm_Thread::issued_max_dose,now]] = true)) >>
S [724] assign currentWarning := iPCA_Types::WarningType::at_max_drug_per_hour
Q [725] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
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
P [725] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
S [727] assign warning.itm.value := iPCA_Types::WarningType::at_max_drug_per_hour
Q [728] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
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
P [728] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
               and I[[warning::itm::value,now]] = WarningType::at_max_drug_per_hour >>
S [731] send warning.itm via warning
Q [732] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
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
P [732] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
S [734] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [736] << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >>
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
P [736] << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >>
S [738] send log_fault.itm via log_fault
Q [739] << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >>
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
P [739] << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >>
S [741] assign issued_max_dose := true
Q [678] << true >>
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
P [747] << (bolus_withheld@now and (exists v~Item that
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
S [752] accept AadlEvent via bolus_withheld
Q [753] << bolus_withheld@now >>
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
P [753] << bolus_withheld@now >>
S [754] assign currentWarning := iPCA_Types::WarningType::at_max_drug_per_hour
Q [755] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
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
P [755] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
S [757] assign warning.itm.value := iPCA_Types::WarningType::at_max_drug_per_hour
Q [758] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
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
P [758] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
               and I[[warning::itm::value,now]] = WarningType::at_max_drug_per_hour >>
S [761] send warning.itm via warning
Q [762] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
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
P [762] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
S [764] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [766] << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >>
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
P [766] << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >>
S [768] send log_fault.itm via log_fault
Q [678] << true >>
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
P [773] << (hard_limit_violation@now and (exists v~Item that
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
S [778] accept AadlEvent via hard_limit_violation
Q [779] << hard_limit_violation@now >>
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
P [779] << hard_limit_violation@now >>
S [780] assign currentWarning := iPCA_Types::WarningType::hard_limit_violated
Q [781] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated >>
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
P [781] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated >>
S [783] assign warning.itm.value := iPCA_Types::WarningType::hard_limit_violated
Q [784] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated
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
P [784] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated
               and I[[warning::itm::value,now]] = WarningType::hard_limit_violated >>
S [787] send warning.itm via warning
Q [788] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated >>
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
P [788] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated >>
S [790] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [792] << I[[log_fault::itm::value::warning,now]] = WarningType::hard_limit_violated >>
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
P [792] << I[[log_fault::itm::value::warning,now]] = WarningType::hard_limit_violated >>
S [794] send log_fault.itm via log_fault
Q [678] << true >>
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
P [799] << (drug_not_in_library@now and (exists v~Item that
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
S [804] accept AadlEvent via drug_not_in_library
Q [805] << drug_not_in_library@now >>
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
P [805] << drug_not_in_library@now >>
S [806] assign currentWarning := iPCA_Types::WarningType::drug_not_in_library
Q [807] << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library >>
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
P [807] << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library >>
S [809] assign warning.itm.value := iPCA_Types::WarningType::drug_not_in_library
Q [810] << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library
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
P [810] << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library
               and I[[warning::itm::value,now]] = WarningType::drug_not_in_library >>
S [813] send warning.itm via warning
Q [814] << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library >>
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
P [814] << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library >>
S [816] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [818] << I[[log_fault::itm::value::warning,now]] = WarningType::drug_not_in_library >>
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
P [818] << I[[log_fault::itm::value::warning,now]] = WarningType::drug_not_in_library >>
S [820] send log_fault.itm via log_fault
Q [678] << true >>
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
P [825] << (security_fault@now and (exists v~Item that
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
S [830] accept AadlEvent via security_fault
Q [831] << security_fault@now >>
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
P [831] << security_fault@now >>
S [832] assign currentWarning := iPCA_Types::WarningType::Security_Fault
Q [833] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault >>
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
P [833] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault >>
S [835] assign warning.itm.value := iPCA_Types::WarningType::Security_Fault
Q [836] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault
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
P [836] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault
               and I[[warning::itm::value,now]] = WarningType::Security_Fault >>
S [839] send warning.itm via warning
Q [840] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault >>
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
P [840] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault >>
S [842] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [844] << I[[log_fault::itm::value::warning,now]] = WarningType::Security_Fault >>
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
P [844] << I[[log_fault::itm::value::warning,now]] = WarningType::Security_Fault >>
S [846] send log_fault.itm via log_fault
Q [678] << true >>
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
P [851] << (empty_res@now and (exists v~Item that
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
S [856] accept AadlEvent via empty_res
Q [857] << empty_res@now >>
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
P [857] << empty_res@now >>
S [858] send new AadlEvent() via stop_pumping_completely
Q [859] << empty_res@now >>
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
P [859] << empty_res@now >>
S [860] assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir
Q [861] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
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
P [861] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
S [863] assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir
Q [864] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir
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
P [864] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir
               and I[[alarm::itm::value,now]] = AlarmType::Empty_Reservoir >>
S [867] send alarm.itm via alarm
Q [868] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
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
P [868] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
S [870] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [872] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Empty_Reservoir >>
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
P [872] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Empty_Reservoir >>
S [874] send log_fault.itm via log_fault
Q [678] << true >>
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
P [879] << (low_res@now and (exists v~Item that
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
S [884] accept AadlEvent via low_res
Q [885] << low_res@now >>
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
P [885] << low_res@now >>
S [886] send new AadlEvent() via pump_at_KVO_rate
Q [887] << low_res@now >>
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
P [887] << low_res@now >>
S [888] assign currentWarning := iPCA_Types::WarningType::Low_Reservoir
Q [889] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir >>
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
P [889] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir >>
S [891] assign warning.itm.value := iPCA_Types::WarningType::Low_Reservoir
Q [892] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir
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
P [892] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir
               and I[[warning::itm::value,now]] = WarningType::Low_Reservoir >>
S [895] send warning.itm via warning
Q [896] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir >>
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
P [896] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir >>
S [898] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [900] << I[[log_fault::itm::value::warning,now]] = WarningType::Low_Reservoir >>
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
P [900] << I[[log_fault::itm::value::warning,now]] = WarningType::Low_Reservoir >>
S [902] send log_fault.itm via log_fault
Q [678] << true >>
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
P [907] << (priming_failure@now and (exists v~Item that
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
S [912] accept AadlEvent via priming_failure
Q [913] << priming_failure@now >>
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
P [913] << priming_failure@now >>
S [914] assign currentWarning := iPCA_Types::WarningType::Priming_Failure
Q [915] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure >>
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
P [915] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure >>
S [917] assign warning.itm.value := iPCA_Types::WarningType::Priming_Failure
Q [918] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure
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
P [918] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure
               and I[[warning::itm::value,now]] = WarningType::Priming_Failure >>
S [921] send warning.itm via warning
Q [922] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure >>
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
P [922] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure >>
S [924] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [926] << I[[log_fault::itm::value::warning,now]] = WarningType::Priming_Failure >>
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
P [926] << I[[log_fault::itm::value::warning,now]] = WarningType::Priming_Failure >>
S [928] send log_fault.itm via log_fault
Q [678] << true >>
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
P [933] << (pump_hpt@now and (exists v~Item that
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
S [938] accept AadlEvent via pump_hpt
Q [939] << pump_hpt@now >>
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
P [939] << pump_hpt@now >>
S [940] send new AadlEvent() via stop_pumping_completely
Q [941] << pump_hpt@now >>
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
P [941] << pump_hpt@now >>
S [942] assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated
Q [943] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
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
P [943] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
S [945] assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated
Q [946] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated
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
P [946] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated
               and I[[alarm::itm::value,now]] = AlarmType::Pump_Overheated >>
S [949] send alarm.itm via alarm
Q [950] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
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
P [950] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
S [952] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [954] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Pump_Overheated >>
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
P [954] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Pump_Overheated >>
S [956] send log_fault.itm via log_fault
Q [678] << true >>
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
P [961] << (defective_btty@now and (exists v~Item that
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
S [966] accept AadlEvent via defective_btty
Q [967] << defective_btty@now >>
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
P [967] << defective_btty@now
           and (not (I[[Alarm_Thread::issued_defective_battery,now]] = true)) >>
S [969] assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery
Q [970] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery >>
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
P [970] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery >>
S [972] assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery
Q [973] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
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
P [973] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               and I[[alarm::itm::value,now]] = AlarmType::Defective_Battery >>
S [976] send alarm.itm via alarm
Q [977] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery >>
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
P [977] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery >>
S [979] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [981] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Defective_Battery >>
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
P [981] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Defective_Battery >>
S [983] send log_fault.itm via log_fault
Q [984] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Defective_Battery >>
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
P [984] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Defective_Battery >>
S [986] assign issued_defective_battery := true
Q [678] << true >>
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
P [992] << (low_battery_warning@now and (exists v~Item that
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
S [997] accept AadlEvent via low_battery_warning
Q [998] << low_battery_warning@now >>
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
P [998] << low_battery_warning@now >>
S [999] send new AadlEvent() via pump_at_KVO_rate
Q [1000] << low_battery_warning@now >>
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
P [1000] << low_battery_warning@now
            and (not (I[[Alarm_Thread::issued_low_battery,now]] = true)) >>
S [1002] assign currentAlarm := iPCA_Types::AlarmType::Low_Battery
Q [1003] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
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
P [1003] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
S [1005] assign alarm.itm.value := iPCA_Types::AlarmType::Low_Battery
Q [1006] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery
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
P [1006] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery
                and I[[alarm::itm::value,now]] = AlarmType::Low_Battery >>
S [1009] send alarm.itm via alarm
Q [1010] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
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
P [1010] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
S [1012] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1014] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Low_Battery >>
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
P [1014] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Low_Battery >>
S [1016] send log_fault.itm via log_fault
Q [1017] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Low_Battery >>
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
P [1017] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Low_Battery >>
S [1019] assign issued_low_battery := true
Q [678] << true >>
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
P [1025] << (voltage_oor@now and (exists v~Item that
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
S [1030] accept AadlEvent via voltage_oor
Q [1031] << voltage_oor@now >>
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
P [1031] << voltage_oor@now
            and (not (I[[Alarm_Thread::issued_voltage_oor,now]] = true)) >>
S [1033] assign currentWarning := iPCA_Types::WarningType::voltage_oor
Q [1034] << I[[Alarm_Thread::currentWarning,now]] = WarningType::voltage_oor >>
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
P [1034] << I[[Alarm_Thread::currentWarning,now]] = WarningType::voltage_oor >>
S [1036] assign warning.itm.value := iPCA_Types::WarningType::voltage_oor
Q [1037] << I[[Alarm_Thread::currentWarning,now]] = WarningType::voltage_oor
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
P [1037] << I[[Alarm_Thread::currentWarning,now]] = WarningType::voltage_oor
                and I[[warning::itm::value,now]] = WarningType::voltage_oor >>
S [1040] send warning.itm via warning
Q [1041] << I[[Alarm_Thread::currentWarning,now]] = WarningType::voltage_oor >>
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
P [1041] << I[[Alarm_Thread::currentWarning,now]] = WarningType::voltage_oor >>
S [1043] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1045] << I[[log_fault::itm::value::warning,now]] = WarningType::voltage_oor >>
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
P [1045] << I[[log_fault::itm::value::warning,now]] = WarningType::voltage_oor >>
S [1047] send log_fault.itm via log_fault
Q [1048] << I[[log_fault::itm::value::warning,now]] = WarningType::voltage_oor >>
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
P [1048] << I[[log_fault::itm::value::warning,now]] = WarningType::voltage_oor >>
S [1050] assign issued_voltage_oor := true
Q [678] << true >>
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
P [1056] << (supply_failure@now and (exists v~Item that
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
S [1061] accept AadlEvent via supply_failure
Q [1062] << supply_failure@now >>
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
P [1062] << supply_failure@now
            and (not (I[[Alarm_Thread::issued_supply_failure,now]] = true)) >>
S [1064] assign currentAlarm := iPCA_Types::AlarmType::Power_Supply_Failure
Q [1065] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Power_Supply_Failure >>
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
P [1065] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Power_Supply_Failure >>
S [1067] assign alarm.itm.value := iPCA_Types::AlarmType::Power_Supply_Failure
Q [1068] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Power_Supply_Failure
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
P [1068] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Power_Supply_Failure
                and I[[alarm::itm::value,now]] = AlarmType::Power_Supply_Failure >>
S [1071] send alarm.itm via alarm
Q [1072] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Power_Supply_Failure >>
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
P [1072] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Power_Supply_Failure >>
S [1074] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1076] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Power_Supply_Failure >>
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
P [1076] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Power_Supply_Failure >>
S [1078] send log_fault.itm via log_fault
Q [1079] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Power_Supply_Failure >>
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
P [1079] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Power_Supply_Failure >>
S [1081] assign issued_supply_failure := true
Q [678] << true >>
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
P [1087] << (battery_backup@now and (exists v~Item that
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
S [1092] accept AadlEvent via battery_backup
Q [1093] << battery_backup@now >>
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
P [1093] << battery_backup@now
            and (not (I[[Alarm_Thread::issued_battery_backup,now]] = true)) >>
S [1095] assign currentWarning := iPCA_Types::WarningType::Battery_Backup
Q [1096] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Battery_Backup >>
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
P [1096] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Battery_Backup >>
S [1098] assign warning.itm.value := iPCA_Types::WarningType::Battery_Backup
Q [1099] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Battery_Backup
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
P [1099] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Battery_Backup
                and I[[warning::itm::value,now]] = WarningType::Battery_Backup >>
S [1102] send warning.itm via warning
Q [1103] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Battery_Backup >>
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
P [1103] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Battery_Backup >>
S [1105] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1107] << I[[log_fault::itm::value::warning,now]] = WarningType::Battery_Backup >>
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
P [1107] << I[[log_fault::itm::value::warning,now]] = WarningType::Battery_Backup >>
S [1109] send log_fault.itm via log_fault
Q [1110] << I[[log_fault::itm::value::warning,now]] = WarningType::Battery_Backup >>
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
P [1110] << I[[log_fault::itm::value::warning,now]] = WarningType::Battery_Backup >>
S [1112] assign issued_battery_backup := true
Q [678] << true >>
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
P [1118] << (no_power@now and (exists v~Item that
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
S [1123] accept AadlEvent via no_power
Q [1124] << no_power@now >>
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
P [1124] << no_power@now >>
S [1125] send new AadlEvent() via stop_pumping_completely
Q [1126] << no_power@now >>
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
P [1131] << (upstream_occlusion@now and (exists v~Item that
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
S [1136] accept AadlEvent via upstream_occlusion
Q [1137] << upstream_occlusion@now >>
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
P [1137] << upstream_occlusion@now >>
S [1138] send new AadlEvent() via stop_pumping_completely
Q [1139] << upstream_occlusion@now >>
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
P [1139] << upstream_occlusion@now >>
S [1140] assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion
Q [1141] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion >>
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
P [1141] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion >>
S [1143] assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion
Q [1144] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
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
P [1144] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
                and I[[alarm::itm::value,now]] = AlarmType::upstream_occlusion >>
S [1147] send alarm.itm via alarm
Q [1148] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion >>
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
P [1148] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion >>
S [1150] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1152] << I[[log_fault::itm::value::alarm,now]] = AlarmType::upstream_occlusion >>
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
P [1152] << I[[log_fault::itm::value::alarm,now]] = AlarmType::upstream_occlusion >>
S [1154] send log_fault.itm via log_fault
Q [678] << true >>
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
P [1159] << (downstream_occlusion@now and (exists v~Item that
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
S [1164] accept AadlEvent via downstream_occlusion
Q [1165] << downstream_occlusion@now >>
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
P [1165] << downstream_occlusion@now >>
S [1166] send new AadlEvent() via stop_pumping_completely
Q [1167] << downstream_occlusion@now >>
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
P [1167] << downstream_occlusion@now >>
S [1168] assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion
Q [1169] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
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
P [1169] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
S [1171] assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion
Q [1172] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion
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
P [1172] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion
                and I[[alarm::itm::value,now]] = AlarmType::downstream_occlusion >>
S [1175] send alarm.itm via alarm
Q [1176] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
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
P [1176] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
S [1178] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1180] << I[[log_fault::itm::value::alarm,now]] = AlarmType::downstream_occlusion >>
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
P [1180] << I[[log_fault::itm::value::alarm,now]] = AlarmType::downstream_occlusion >>
S [1182] send log_fault.itm via log_fault
Q [678] << true >>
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
P [1187] << (bubble@now and (exists v~Item that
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
S [1192] accept AadlEvent via bubble
Q [1193] << bubble@now >>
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
P [1193] << bubble@now >>
S [1194] send new AadlEvent() via stop_pumping_completely
Q [1195] << bubble@now >>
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
P [1195] << bubble@now >>
S [1196] assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line
Q [1197] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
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
P [1197] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
S [1199] assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line
Q [1200] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line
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
P [1200] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line
                and I[[alarm::itm::value,now]] = AlarmType::Air_In_Line >>
S [1203] send alarm.itm via alarm
Q [1204] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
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
P [1204] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
S [1206] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1208] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Air_In_Line >>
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
P [1208] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Air_In_Line >>
S [1210] send log_fault.itm via log_fault
Q [678] << true >>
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
P [1215] << (door_opened@now and (exists v~Item that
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
S [1220] accept AadlEvent via door_opened
Q [1221] << door_opened@now >>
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
P [1221] << door_opened@now
            and (not (I[[pumping_mode::itm::value,now]] = PumpingMode::Off)) >>
S [1223] assign currentAlarm := iPCA_Types::AlarmType::Open_Door
Q [1224] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Open_Door >>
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
P [1224] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Open_Door >>
S [1226] assign alarm.itm.value := iPCA_Types::AlarmType::Open_Door
Q [1227] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Open_Door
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
P [1227] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Open_Door
                and I[[alarm::itm::value,now]] = AlarmType::Open_Door >>
S [1230] send alarm.itm via alarm
Q [1231] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Open_Door >>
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
P [1231] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Open_Door >>
S [1233] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1235] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Open_Door >>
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
P [1235] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Open_Door >>
S [1237] send log_fault.itm via log_fault
Q [678] << true >>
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
P [1243] << (alert_stop_start@now and (exists v~Item that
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
S [1248] accept AadlEvent via alert_stop_start
Q [1249] << alert_stop_start@now >>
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
P [1249] << alert_stop_start@now >>
S [1250] send new AadlEvent() via stop_pumping_completely
Q [1251] << alert_stop_start@now >>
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
P [1251] << alert_stop_start@now >>
S [1252] assign currentAlarm := iPCA_Types::AlarmType::Alert_Stop_Start
Q [1253] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start >>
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
P [1253] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start >>
S [1255] assign alarm.itm.value := iPCA_Types::AlarmType::Alert_Stop_Start
Q [1256] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start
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
P [1256] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start
                and I[[alarm::itm::value,now]] = AlarmType::Alert_Stop_Start >>
S [1259] send alarm.itm via alarm
Q [1260] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start >>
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
P [1260] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start >>
S [1262] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1264] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Alert_Stop_Start >>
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
P [1264] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Alert_Stop_Start >>
S [1266] send log_fault.itm via log_fault
Q [678] << true >>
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
P [1271] << (long_pause@now and (exists v~Item that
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
S [1276] accept AadlEvent via long_pause
Q [1277] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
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
P [1277] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1278] assign currentWarning := iPCA_Types::WarningType::Long_Pause
Q [1279] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause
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
P [1279] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1281] assign warning.itm.value := iPCA_Types::WarningType::Long_Pause
Q [1282] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause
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
P [1282] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause
                and I[[warning::itm::value,now]] = WarningType::Long_Pause
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1285] send warning.itm via warning
Q [1286] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause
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
P [1286] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1288] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1290] << I[[log_fault::itm::value::warning,now]] = WarningType::Long_Pause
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
P [1290] << I[[log_fault::itm::value::warning,now]] = WarningType::Long_Pause
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1292] send log_fault.itm via log_fault
Q [1293] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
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
P [1293] << (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
            and (not (I[[pumping_mode::itm::value,now]] = PumpingMode::Off)) >>
S [1294] send new AadlEvent() via pump_at_KVO_rate
Q [678] << true >>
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
P [1299] << (basal_overinfusion@now and (exists v~Item that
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
S [1304] accept AadlEvent via basal_overinfusion
Q [1305] << basal_overinfusion@now >>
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
P [1305] << basal_overinfusion@now >>
S [1306] send new AadlEvent() via pump_at_KVO_rate
Q [1307] << basal_overinfusion@now >>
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
P [1307] << basal_overinfusion@now
            and (not (I[[Alarm_Thread::issued_basal_over,now]] = true)) >>
S [1309] assign currentAlarm := iPCA_Types::AlarmType::basal_overinfusion
Q [1310] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion >>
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
P [1310] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion >>
S [1312] assign alarm.itm.value := iPCA_Types::AlarmType::basal_overinfusion
Q [1313] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion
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
P [1313] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion
                and I[[alarm::itm::value,now]] = AlarmType::basal_overinfusion >>
S [1316] send alarm.itm via alarm
Q [1317] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion >>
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
P [1317] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion >>
S [1319] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1321] << I[[log_fault::itm::value::alarm,now]] = AlarmType::basal_overinfusion >>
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
P [1321] << I[[log_fault::itm::value::alarm,now]] = AlarmType::basal_overinfusion >>
S [1323] send log_fault.itm via log_fault
Q [1324] << I[[log_fault::itm::value::alarm,now]] = AlarmType::basal_overinfusion >>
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
P [1324] << I[[log_fault::itm::value::alarm,now]] = AlarmType::basal_overinfusion >>
S [1326] assign issued_basal_over := true
Q [678] << true >>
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
P [1332] << (bolus_overinfusion@now and (exists v~Item that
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
S [1337] accept AadlEvent via bolus_overinfusion
Q [1338] << bolus_overinfusion@now >>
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
P [1338] << bolus_overinfusion@now >>
S [1339] send new AadlEvent() via pump_at_KVO_rate
Q [1340] << bolus_overinfusion@now >>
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
P [1340] << bolus_overinfusion@now
            and (not (I[[Alarm_Thread::issued_bolus_over,now]] = true)) >>
S [1342] assign currentAlarm := iPCA_Types::AlarmType::bolus_overinfusion
Q [1343] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion >>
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
P [1343] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion >>
S [1345] assign alarm.itm.value := iPCA_Types::AlarmType::bolus_overinfusion
Q [1346] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion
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
P [1346] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion
                and I[[alarm::itm::value,now]] = AlarmType::bolus_overinfusion >>
S [1349] send alarm.itm via alarm
Q [1350] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion >>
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
P [1350] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion >>
S [1352] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1354] << I[[log_fault::itm::value::alarm,now]] = AlarmType::bolus_overinfusion >>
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
P [1354] << I[[log_fault::itm::value::alarm,now]] = AlarmType::bolus_overinfusion >>
S [1356] send log_fault.itm via log_fault
Q [1357] << I[[log_fault::itm::value::alarm,now]] = AlarmType::bolus_overinfusion >>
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
P [1357] << I[[log_fault::itm::value::alarm,now]] = AlarmType::bolus_overinfusion >>
S [1359] assign issued_bolus_over := true
Q [678] << true >>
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
P [1365] << (square_bolus_overinfusion@now and (exists v~Item that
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
S [1370] accept AadlEvent via square_bolus_overinfusion
Q [1371] << square_bolus_overinfusion@now >>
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
P [1371] << square_bolus_overinfusion@now >>
S [1372] send new AadlEvent() via pump_at_KVO_rate
Q [1373] << square_bolus_overinfusion@now >>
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
P [1373] << square_bolus_overinfusion@now
            and (not (I[[Alarm_Thread::issued_square_bolus_over,now]] = true)) >>
S [1375] assign currentAlarm := iPCA_Types::AlarmType::square_bolus_overinfusion
Q [1376] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion >>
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
P [1376] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion >>
S [1378] assign alarm.itm.value := iPCA_Types::AlarmType::square_bolus_overinfusion
Q [1379] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion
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
P [1379] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion
                and I[[alarm::itm::value,now]] = AlarmType::square_bolus_overinfusion >>
S [1382] send alarm.itm via alarm
Q [1383] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion >>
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
P [1383] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion >>
S [1385] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1387] << I[[log_fault::itm::value::alarm,now]] = AlarmType::square_bolus_overinfusion >>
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
P [1387] << I[[log_fault::itm::value::alarm,now]] = AlarmType::square_bolus_overinfusion >>
S [1389] send log_fault.itm via log_fault
Q [1390] << I[[log_fault::itm::value::alarm,now]] = AlarmType::square_bolus_overinfusion >>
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
P [1390] << I[[log_fault::itm::value::alarm,now]] = AlarmType::square_bolus_overinfusion >>
S [1392] assign issued_square_bolus_over := true
Q [678] << true >>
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
P [1398] << (basal_underinfusion@now and (exists v~Item that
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
S [1403] accept AadlEvent via basal_underinfusion
Q [1404] << basal_underinfusion@now >>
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
P [1404] << basal_underinfusion@now
            and (not (I[[Alarm_Thread::issued_basal_under,now]] = true)) >>
S [1406] assign currentWarning := iPCA_Types::WarningType::basal_underinfusion
Q [1407] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion >>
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
P [1407] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion >>
S [1409] assign warning.itm.value := iPCA_Types::WarningType::basal_underinfusion
Q [1410] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion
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
P [1410] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion
                and I[[warning::itm::value,now]] = WarningType::basal_underinfusion >>
S [1413] send warning.itm via warning
Q [1414] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion >>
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
P [1414] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion >>
S [1416] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1418] << I[[log_fault::itm::value::warning,now]] = WarningType::basal_underinfusion >>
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
P [1418] << I[[log_fault::itm::value::warning,now]] = WarningType::basal_underinfusion >>
S [1420] send log_fault.itm via log_fault
Q [1421] << I[[log_fault::itm::value::warning,now]] = WarningType::basal_underinfusion >>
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
P [1421] << I[[log_fault::itm::value::warning,now]] = WarningType::basal_underinfusion >>
S [1423] assign issued_basal_under := true
Q [678] << true >>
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
P [1429] << (bolus_underinfusion@now and (exists v~Item that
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
S [1434] accept AadlEvent via bolus_underinfusion
Q [1435] << bolus_underinfusion@now >>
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
P [1435] << bolus_underinfusion@now
            and (not (I[[Alarm_Thread::issued_bolus_under,now]] = true)) >>
S [1437] assign currentWarning := iPCA_Types::WarningType::bolus_underinfusion
Q [1438] << I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion >>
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
P [1438] << I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion >>
S [1440] assign warning.itm.value := iPCA_Types::WarningType::bolus_underinfusion
Q [1441] << I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion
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
P [1441] << I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion
                and I[[warning::itm::value,now]] = WarningType::bolus_underinfusion >>
S [1444] send warning.itm via warning
Q [1445] << I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion >>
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
P [1445] << I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion >>
S [1447] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1449] << I[[log_fault::itm::value::warning,now]] = WarningType::bolus_underinfusion >>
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
P [1449] << I[[log_fault::itm::value::warning,now]] = WarningType::bolus_underinfusion >>
S [1451] send log_fault.itm via log_fault
Q [1452] << I[[log_fault::itm::value::warning,now]] = WarningType::bolus_underinfusion >>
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
P [1452] << I[[log_fault::itm::value::warning,now]] = WarningType::bolus_underinfusion >>
S [1454] assign issued_bolus_under := true
Q [678] << true >>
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
P [1460] << (square_bolus_underinfusion@now and (exists v~Item that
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
S [1465] accept AadlEvent via square_bolus_underinfusion
Q [1466] << square_bolus_underinfusion@now >>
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
P [1466] << square_bolus_underinfusion@now
            and (not (I[[Alarm_Thread::issued_square_bolus_under,now]] = true)) >>
S [1468] assign currentWarning := iPCA_Types::WarningType::square_bolus_underinfusion
Q [1469] << I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion >>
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
P [1469] << I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion >>
S [1471] assign warning.itm.value := iPCA_Types::WarningType::square_bolus_underinfusion
Q [1472] << I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion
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
P [1472] << I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion
                and I[[warning::itm::value,now]] = WarningType::square_bolus_underinfusion >>
S [1475] send warning.itm via warning
Q [1476] << I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion >>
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
P [1476] << I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion >>
S [1478] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1480] << I[[log_fault::itm::value::warning,now]] = WarningType::square_bolus_underinfusion >>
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
P [1480] << I[[log_fault::itm::value::warning,now]] = WarningType::square_bolus_underinfusion >>
S [1482] send log_fault.itm via log_fault
Q [1483] << I[[log_fault::itm::value::warning,now]] = WarningType::square_bolus_underinfusion >>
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
P [1483] << I[[log_fault::itm::value::warning,now]] = WarningType::square_bolus_underinfusion >>
S [1485] assign issued_square_bolus_under := true
Q [678] << true >>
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
P [1491] << (cp_reset_alarm@now and (exists v~Item that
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
S [1496] accept AadlEvent via cp_reset_alarm
Q [679] << true >>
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
P [1501] << (stop_button_pressed@now and (exists v~Item that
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
S [1506] accept AadlEvent via stop_button_pressed
Q [679] << true >>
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
P [1511] << true >>
S [1515] assign currentAlarm := iPCA_Types::AlarmType::No_Alarm
Q [1516] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm >>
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
P [1516] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm >>
S [1518] assign currentWarning := iPCA_Types::WarningType::No_Warning
Q [1519] << I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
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
P [1519] << I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
S [1521] assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm
Q [1522] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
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
P [1522] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
S [1524] send alarm.itm via alarm
Q [1525] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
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
P [1525] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
S [1527] assign warning.itm.value := iPCA_Types::WarningType::No_Warning
Q [1528] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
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
P [1528] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
S [1530] send warning.itm via warning
Q [1531] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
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
P [1531] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
S [1533] assign issued_max_dose := false
Q [1534] << I[[Alarm_Thread::issued_max_dose,now]] = false >>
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
P [1534] << I[[Alarm_Thread::issued_max_dose,now]] = false >>
S [1535] assign issued_defective_battery := false
Q [1536] << I[[Alarm_Thread::issued_defective_battery,now]] = false >>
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
P [1536] << I[[Alarm_Thread::issued_defective_battery,now]] = false >>
S [1538] assign issued_low_battery := false
Q [1539] << I[[Alarm_Thread::issued_low_battery,now]] = false >>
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
P [1539] << I[[Alarm_Thread::issued_low_battery,now]] = false >>
S [1541] assign issued_voltage_oor := false
Q [1542] << I[[Alarm_Thread::issued_voltage_oor,now]] = false >>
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
P [1542] << I[[Alarm_Thread::issued_voltage_oor,now]] = false >>
S [1544] assign issued_supply_failure := false
Q [1545] << I[[Alarm_Thread::issued_supply_failure,now]] = false >>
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
P [1545] << I[[Alarm_Thread::issued_supply_failure,now]] = false >>
S [1547] assign issued_battery_backup := false
Q [1548] << I[[Alarm_Thread::issued_battery_backup,now]] = false >>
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
P [1548] << I[[Alarm_Thread::issued_battery_backup,now]] = false >>
S [1550] assign issued_basal_over := false
Q [1551] << I[[Alarm_Thread::issued_basal_over,now]] = false >>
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
P [1551] << I[[Alarm_Thread::issued_basal_over,now]] = false >>
S [1553] assign issued_bolus_over := false
Q [1554] << I[[Alarm_Thread::issued_bolus_over,now]] = false >>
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
P [1554] << I[[Alarm_Thread::issued_bolus_over,now]] = false >>
S [1556] assign issued_square_bolus_over := false
Q [1557] << I[[Alarm_Thread::issued_square_bolus_over,now]] = false >>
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
P [1557] << I[[Alarm_Thread::issued_square_bolus_over,now]] = false >>
S [1559] assign issued_basal_under := false
Q [1560] << I[[Alarm_Thread::issued_basal_under,now]] = false >>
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
P [1560] << I[[Alarm_Thread::issued_basal_under,now]] = false >>
S [1562] assign issued_bolus_under := false
Q [1563] << I[[Alarm_Thread::issued_bolus_under,now]] = false >>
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
P [1563] << I[[Alarm_Thread::issued_bolus_under,now]] = false >>
S [1565] assign issued_square_bolus_under := false
Q [678] << true >>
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
P [1570] << (quit@now and (exists v~Item that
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
S [1575] accept AadlEvent via quit
Q [1576] << quit@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::quit_normal.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end AT_1.Alarm_Thread.i
