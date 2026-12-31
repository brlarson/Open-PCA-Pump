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
P [705] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and I[[iPCA_Assertions::NO_ALARM,now]] = true
               and I[[iPCA_Assertions::NO_WARNING,now]] = true >>
S [724] assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm
Q [725] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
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
P [725] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
S [727] send alarm.itm via alarm
Q [723] << true >>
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
P [705] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and I[[iPCA_Assertions::NO_ALARM,now]] = true
               and I[[iPCA_Assertions::NO_WARNING,now]] = true >>
S [732] assign warning.itm.value := iPCA_Types::WarningType::No_Warning
Q [733] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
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
P [733] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
S [735] send warning.itm via warning
Q [731] << true >>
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
P [745] << (max_dose_warning@now and (exists v~Item that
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
S [750] accept AadlEvent via max_dose_warning
Q [751] << max_dose_warning@now >>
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
P [751] << max_dose_warning@now >>
S [752] send new AadlEvent() via pump_at_KVO_rate
Q [753] << max_dose_warning@now >>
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
P [753] << max_dose_warning@now
           and (not (I[[Alarm_Thread::issued_max_dose,now]] = true)) >>
S [755] assign currentWarning := iPCA_Types::WarningType::at_max_drug_per_hour
Q [756] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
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
P [756] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
S [758] assign warning.itm.value := iPCA_Types::WarningType::at_max_drug_per_hour
Q [759] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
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
P [759] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
               and I[[warning::itm::value,now]] = WarningType::at_max_drug_per_hour >>
S [762] send warning.itm via warning
Q [763] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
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
P [763] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
S [765] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [767] << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >>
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
P [767] << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >>
S [769] send log_fault.itm via log_fault
Q [770] << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >>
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
P [770] << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >>
S [772] assign issued_max_dose := true
Q [709] << true >>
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
P [778] << (bolus_withheld@now and (exists v~Item that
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
S [783] accept AadlEvent via bolus_withheld
Q [784] << bolus_withheld@now >>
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
P [784] << bolus_withheld@now >>
S [785] assign currentWarning := iPCA_Types::WarningType::at_max_drug_per_hour
Q [786] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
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
P [786] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
S [788] assign warning.itm.value := iPCA_Types::WarningType::at_max_drug_per_hour
Q [789] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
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
P [789] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
               and I[[warning::itm::value,now]] = WarningType::at_max_drug_per_hour >>
S [792] send warning.itm via warning
Q [793] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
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
P [793] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
S [795] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [797] << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >>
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
P [797] << I[[log_fault::itm::value::warning,now]] = WarningType::at_max_drug_per_hour >>
S [799] send log_fault.itm via log_fault
Q [709] << true >>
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
P [804] << (hard_limit_violation@now and (exists v~Item that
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
S [809] accept AadlEvent via hard_limit_violation
Q [810] << hard_limit_violation@now >>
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
P [810] << hard_limit_violation@now >>
S [811] assign currentWarning := iPCA_Types::WarningType::hard_limit_violated
Q [812] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated >>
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
P [812] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated >>
S [814] assign warning.itm.value := iPCA_Types::WarningType::hard_limit_violated
Q [815] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated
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
P [815] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated
               and I[[warning::itm::value,now]] = WarningType::hard_limit_violated >>
S [818] send warning.itm via warning
Q [819] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated >>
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
P [819] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated >>
S [821] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [823] << I[[log_fault::itm::value::warning,now]] = WarningType::hard_limit_violated >>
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
P [823] << I[[log_fault::itm::value::warning,now]] = WarningType::hard_limit_violated >>
S [825] send log_fault.itm via log_fault
Q [709] << true >>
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
P [830] << (drug_not_in_library@now and (exists v~Item that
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
S [835] accept AadlEvent via drug_not_in_library
Q [836] << drug_not_in_library@now >>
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
P [836] << drug_not_in_library@now >>
S [837] assign currentWarning := iPCA_Types::WarningType::drug_not_in_library
Q [838] << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library >>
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
P [838] << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library >>
S [840] assign warning.itm.value := iPCA_Types::WarningType::drug_not_in_library
Q [841] << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library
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
P [841] << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library
               and I[[warning::itm::value,now]] = WarningType::drug_not_in_library >>
S [844] send warning.itm via warning
Q [845] << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library >>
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
P [845] << I[[Alarm_Thread::currentWarning,now]] = WarningType::drug_not_in_library >>
S [847] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [849] << I[[log_fault::itm::value::warning,now]] = WarningType::drug_not_in_library >>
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
P [849] << I[[log_fault::itm::value::warning,now]] = WarningType::drug_not_in_library >>
S [851] send log_fault.itm via log_fault
Q [709] << true >>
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
P [856] << (security_fault@now and (exists v~Item that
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
S [861] accept AadlEvent via security_fault
Q [862] << security_fault@now >>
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
P [862] << security_fault@now >>
S [863] assign currentWarning := iPCA_Types::WarningType::Security_Fault
Q [864] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault >>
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
P [864] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault >>
S [866] assign warning.itm.value := iPCA_Types::WarningType::Security_Fault
Q [867] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault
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
P [867] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault
               and I[[warning::itm::value,now]] = WarningType::Security_Fault >>
S [870] send warning.itm via warning
Q [871] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault >>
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
P [871] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Security_Fault >>
S [873] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [875] << I[[log_fault::itm::value::warning,now]] = WarningType::Security_Fault >>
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
P [875] << I[[log_fault::itm::value::warning,now]] = WarningType::Security_Fault >>
S [877] send log_fault.itm via log_fault
Q [709] << true >>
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
P [882] << (empty_res@now and (exists v~Item that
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
S [887] accept AadlEvent via empty_res
Q [888] << empty_res@now >>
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
P [888] << empty_res@now >>
S [889] send new AadlEvent() via stop_pumping_completely
Q [890] << empty_res@now >>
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
P [890] << empty_res@now >>
S [891] assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir
Q [892] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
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
P [892] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
S [894] assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir
Q [895] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir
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
P [895] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir
               and I[[alarm::itm::value,now]] = AlarmType::Empty_Reservoir >>
S [898] send alarm.itm via alarm
Q [899] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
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
P [899] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
S [901] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [903] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Empty_Reservoir >>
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
P [903] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Empty_Reservoir >>
S [905] send log_fault.itm via log_fault
Q [709] << true >>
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
P [910] << (low_res@now and (exists v~Item that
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
S [915] accept AadlEvent via low_res
Q [916] << low_res@now >>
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
P [916] << low_res@now >>
S [917] send new AadlEvent() via pump_at_KVO_rate
Q [918] << low_res@now >>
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
P [918] << low_res@now >>
S [919] assign currentWarning := iPCA_Types::WarningType::Low_Reservoir
Q [920] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir >>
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
P [920] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir >>
S [922] assign warning.itm.value := iPCA_Types::WarningType::Low_Reservoir
Q [923] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir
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
P [923] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir
               and I[[warning::itm::value,now]] = WarningType::Low_Reservoir >>
S [926] send warning.itm via warning
Q [927] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir >>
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
P [927] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir >>
S [929] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [931] << I[[log_fault::itm::value::warning,now]] = WarningType::Low_Reservoir >>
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
P [931] << I[[log_fault::itm::value::warning,now]] = WarningType::Low_Reservoir >>
S [933] send log_fault.itm via log_fault
Q [709] << true >>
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
P [938] << (priming_failure@now and (exists v~Item that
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
S [943] accept AadlEvent via priming_failure
Q [944] << priming_failure@now >>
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
P [944] << priming_failure@now >>
S [945] assign currentWarning := iPCA_Types::WarningType::Priming_Failure
Q [946] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure >>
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
P [946] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure >>
S [948] assign warning.itm.value := iPCA_Types::WarningType::Priming_Failure
Q [949] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure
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
P [949] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure
               and I[[warning::itm::value,now]] = WarningType::Priming_Failure >>
S [952] send warning.itm via warning
Q [953] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure >>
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
P [953] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure >>
S [955] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [957] << I[[log_fault::itm::value::warning,now]] = WarningType::Priming_Failure >>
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
P [957] << I[[log_fault::itm::value::warning,now]] = WarningType::Priming_Failure >>
S [959] send log_fault.itm via log_fault
Q [709] << true >>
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
P [964] << (pump_hpt@now and (exists v~Item that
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
S [969] accept AadlEvent via pump_hpt
Q [970] << pump_hpt@now >>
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
P [970] << pump_hpt@now >>
S [971] send new AadlEvent() via stop_pumping_completely
Q [972] << pump_hpt@now >>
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
P [972] << pump_hpt@now >>
S [973] assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated
Q [974] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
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
P [974] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
S [976] assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated
Q [977] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated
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
P [977] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated
               and I[[alarm::itm::value,now]] = AlarmType::Pump_Overheated >>
S [980] send alarm.itm via alarm
Q [981] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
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
P [981] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
S [983] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [985] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Pump_Overheated >>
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
P [985] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Pump_Overheated >>
S [987] send log_fault.itm via log_fault
Q [709] << true >>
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
P [992] << (defective_btty@now and (exists v~Item that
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
S [997] accept AadlEvent via defective_btty
Q [998] << defective_btty@now >>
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
P [998] << defective_btty@now
           and (not (I[[Alarm_Thread::issued_defective_battery,now]] = true)) >>
S [1000] assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery
Q [1001] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery >>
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
P [1001] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery >>
S [1003] assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery
Q [1004] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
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
P [1004] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
                and I[[alarm::itm::value,now]] = AlarmType::Defective_Battery >>
S [1007] send alarm.itm via alarm
Q [1008] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery >>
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
P [1008] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery >>
S [1010] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1012] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Defective_Battery >>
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
P [1012] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Defective_Battery >>
S [1014] send log_fault.itm via log_fault
Q [1015] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Defective_Battery >>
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
P [1015] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Defective_Battery >>
S [1017] assign issued_defective_battery := true
Q [709] << true >>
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
P [1023] << (low_battery_warning@now and (exists v~Item that
                                            v in
                                            I[[low_battery_warning::incomingBuffer::elements,now]]))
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
S [1028] accept AadlEvent via low_battery_warning
Q [1029] << low_battery_warning@now >>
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
P [1029] << low_battery_warning@now >>
S [1030] send new AadlEvent() via pump_at_KVO_rate
Q [1031] << low_battery_warning@now >>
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
P [1031] << low_battery_warning@now
            and (not (I[[Alarm_Thread::issued_low_battery,now]] = true)) >>
S [1033] assign currentAlarm := iPCA_Types::AlarmType::Low_Battery
Q [1034] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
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
P [1034] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
S [1036] assign alarm.itm.value := iPCA_Types::AlarmType::Low_Battery
Q [1037] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery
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
P [1037] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery
                and I[[alarm::itm::value,now]] = AlarmType::Low_Battery >>
S [1040] send alarm.itm via alarm
Q [1041] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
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
P [1041] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
S [1043] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1045] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Low_Battery >>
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
P [1045] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Low_Battery >>
S [1047] send log_fault.itm via log_fault
Q [1048] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Low_Battery >>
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
P [1048] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Low_Battery >>
S [1050] assign issued_low_battery := true
Q [709] << true >>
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
P [1056] << (voltage_oor@now and (exists v~Item that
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
S [1061] accept AadlEvent via voltage_oor
Q [1062] << voltage_oor@now >>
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
P [1062] << voltage_oor@now
            and (not (I[[Alarm_Thread::issued_voltage_oor,now]] = true)) >>
S [1064] assign currentWarning := iPCA_Types::WarningType::voltage_oor
Q [1065] << I[[Alarm_Thread::currentWarning,now]] = WarningType::voltage_oor >>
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
P [1065] << I[[Alarm_Thread::currentWarning,now]] = WarningType::voltage_oor >>
S [1067] assign warning.itm.value := iPCA_Types::WarningType::voltage_oor
Q [1068] << I[[Alarm_Thread::currentWarning,now]] = WarningType::voltage_oor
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
P [1068] << I[[Alarm_Thread::currentWarning,now]] = WarningType::voltage_oor
                and I[[warning::itm::value,now]] = WarningType::voltage_oor >>
S [1071] send warning.itm via warning
Q [1072] << I[[Alarm_Thread::currentWarning,now]] = WarningType::voltage_oor >>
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
P [1072] << I[[Alarm_Thread::currentWarning,now]] = WarningType::voltage_oor >>
S [1074] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1076] << I[[log_fault::itm::value::warning,now]] = WarningType::voltage_oor >>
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
P [1076] << I[[log_fault::itm::value::warning,now]] = WarningType::voltage_oor >>
S [1078] send log_fault.itm via log_fault
Q [1079] << I[[log_fault::itm::value::warning,now]] = WarningType::voltage_oor >>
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
P [1079] << I[[log_fault::itm::value::warning,now]] = WarningType::voltage_oor >>
S [1081] assign issued_voltage_oor := true
Q [709] << true >>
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
P [1087] << (supply_failure@now and (exists v~Item that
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
S [1092] accept AadlEvent via supply_failure
Q [1093] << supply_failure@now >>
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
P [1093] << supply_failure@now
            and (not (I[[Alarm_Thread::issued_supply_failure,now]] = true)) >>
S [1095] assign currentAlarm := iPCA_Types::AlarmType::Power_Supply_Failure
Q [1096] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Power_Supply_Failure >>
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
P [1096] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Power_Supply_Failure >>
S [1098] assign alarm.itm.value := iPCA_Types::AlarmType::Power_Supply_Failure
Q [1099] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Power_Supply_Failure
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
P [1099] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Power_Supply_Failure
                and I[[alarm::itm::value,now]] = AlarmType::Power_Supply_Failure >>
S [1102] send alarm.itm via alarm
Q [1103] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Power_Supply_Failure >>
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
P [1103] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Power_Supply_Failure >>
S [1105] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1107] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Power_Supply_Failure >>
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
P [1107] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Power_Supply_Failure >>
S [1109] send log_fault.itm via log_fault
Q [1110] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Power_Supply_Failure >>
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
P [1110] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Power_Supply_Failure >>
S [1112] assign issued_supply_failure := true
Q [709] << true >>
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
P [1118] << (battery_backup@now and (exists v~Item that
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
S [1123] accept AadlEvent via battery_backup
Q [1124] << battery_backup@now >>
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
P [1124] << battery_backup@now
            and (not (I[[Alarm_Thread::issued_battery_backup,now]] = true)) >>
S [1126] assign currentWarning := iPCA_Types::WarningType::Battery_Backup
Q [1127] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Battery_Backup >>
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
P [1127] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Battery_Backup >>
S [1129] assign warning.itm.value := iPCA_Types::WarningType::Battery_Backup
Q [1130] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Battery_Backup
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
P [1130] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Battery_Backup
                and I[[warning::itm::value,now]] = WarningType::Battery_Backup >>
S [1133] send warning.itm via warning
Q [1134] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Battery_Backup >>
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
P [1134] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Battery_Backup >>
S [1136] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1138] << I[[log_fault::itm::value::warning,now]] = WarningType::Battery_Backup >>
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
P [1138] << I[[log_fault::itm::value::warning,now]] = WarningType::Battery_Backup >>
S [1140] send log_fault.itm via log_fault
Q [1141] << I[[log_fault::itm::value::warning,now]] = WarningType::Battery_Backup >>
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
P [1141] << I[[log_fault::itm::value::warning,now]] = WarningType::Battery_Backup >>
S [1143] assign issued_battery_backup := true
Q [709] << true >>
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
P [1149] << (no_power@now and (exists v~Item that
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
S [1154] accept AadlEvent via no_power
Q [1155] << no_power@now >>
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
P [1155] << no_power@now >>
S [1156] send new AadlEvent() via stop_pumping_completely
Q [1157] << no_power@now >>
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
P [1162] << (upstream_occlusion@now and (exists v~Item that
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
S [1167] accept AadlEvent via upstream_occlusion
Q [1168] << upstream_occlusion@now >>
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
P [1168] << upstream_occlusion@now >>
S [1169] send new AadlEvent() via stop_pumping_completely
Q [1170] << upstream_occlusion@now >>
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
P [1170] << upstream_occlusion@now >>
S [1171] assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion
Q [1172] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion >>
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
P [1172] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion >>
S [1174] assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion
Q [1175] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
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
P [1175] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
                and I[[alarm::itm::value,now]] = AlarmType::upstream_occlusion >>
S [1178] send alarm.itm via alarm
Q [1179] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion >>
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
P [1179] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion >>
S [1181] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1183] << I[[log_fault::itm::value::alarm,now]] = AlarmType::upstream_occlusion >>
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
P [1183] << I[[log_fault::itm::value::alarm,now]] = AlarmType::upstream_occlusion >>
S [1185] send log_fault.itm via log_fault
Q [709] << true >>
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
P [1190] << (downstream_occlusion@now and (exists v~Item that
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
S [1195] accept AadlEvent via downstream_occlusion
Q [1196] << downstream_occlusion@now >>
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
P [1196] << downstream_occlusion@now >>
S [1197] send new AadlEvent() via stop_pumping_completely
Q [1198] << downstream_occlusion@now >>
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
P [1198] << downstream_occlusion@now >>
S [1199] assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion
Q [1200] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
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
P [1200] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
S [1202] assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion
Q [1203] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion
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
P [1203] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion
                and I[[alarm::itm::value,now]] = AlarmType::downstream_occlusion >>
S [1206] send alarm.itm via alarm
Q [1207] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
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
P [1207] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
S [1209] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1211] << I[[log_fault::itm::value::alarm,now]] = AlarmType::downstream_occlusion >>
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
P [1211] << I[[log_fault::itm::value::alarm,now]] = AlarmType::downstream_occlusion >>
S [1213] send log_fault.itm via log_fault
Q [709] << true >>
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
P [1218] << (bubble@now and (exists v~Item that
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
S [1223] accept AadlEvent via bubble
Q [1224] << bubble@now >>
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
P [1224] << bubble@now >>
S [1225] send new AadlEvent() via stop_pumping_completely
Q [1226] << bubble@now >>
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
P [1226] << bubble@now >>
S [1227] assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line
Q [1228] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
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
P [1228] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
S [1230] assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line
Q [1231] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line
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
P [1231] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line
                and I[[alarm::itm::value,now]] = AlarmType::Air_In_Line >>
S [1234] send alarm.itm via alarm
Q [1235] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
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
P [1235] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
S [1237] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1239] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Air_In_Line >>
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
P [1239] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Air_In_Line >>
S [1241] send log_fault.itm via log_fault
Q [709] << true >>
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
P [1246] << (door_opened@now and (exists v~Item that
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
S [1251] accept AadlEvent via door_opened
Q [1252] << door_opened@now >>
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
P [1252] << door_opened@now
            and (not (I[[pumping_mode::itm::value,now]] = PumpingMode::Off)) >>
S [1254] assign currentAlarm := iPCA_Types::AlarmType::Open_Door
Q [1255] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Open_Door >>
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
P [1255] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Open_Door >>
S [1257] assign alarm.itm.value := iPCA_Types::AlarmType::Open_Door
Q [1258] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Open_Door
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
P [1258] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Open_Door
                and I[[alarm::itm::value,now]] = AlarmType::Open_Door >>
S [1261] send alarm.itm via alarm
Q [1262] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Open_Door >>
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
P [1262] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Open_Door >>
S [1264] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1266] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Open_Door >>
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
P [1266] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Open_Door >>
S [1268] send log_fault.itm via log_fault
Q [709] << true >>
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
P [1274] << (alert_stop_start@now and (exists v~Item that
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
S [1279] accept AadlEvent via alert_stop_start
Q [1280] << alert_stop_start@now >>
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
P [1280] << alert_stop_start@now >>
S [1281] send new AadlEvent() via stop_pumping_completely
Q [1282] << alert_stop_start@now >>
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
P [1282] << alert_stop_start@now >>
S [1283] assign currentAlarm := iPCA_Types::AlarmType::Alert_Stop_Start
Q [1284] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start >>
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
P [1284] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start >>
S [1286] assign alarm.itm.value := iPCA_Types::AlarmType::Alert_Stop_Start
Q [1287] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start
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
P [1287] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start
                and I[[alarm::itm::value,now]] = AlarmType::Alert_Stop_Start >>
S [1290] send alarm.itm via alarm
Q [1291] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start >>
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
P [1291] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Alert_Stop_Start >>
S [1293] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1295] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Alert_Stop_Start >>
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
P [1295] << I[[log_fault::itm::value::alarm,now]] = AlarmType::Alert_Stop_Start >>
S [1297] send log_fault.itm via log_fault
Q [709] << true >>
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
P [1302] << (long_pause@now and (exists v~Item that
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
S [1307] accept AadlEvent via long_pause
Q [1308] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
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
P [1308] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1309] assign currentWarning := iPCA_Types::WarningType::Long_Pause
Q [1310] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause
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
P [1310] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1312] assign warning.itm.value := iPCA_Types::WarningType::Long_Pause
Q [1313] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause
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
P [1313] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause
                and I[[warning::itm::value,now]] = WarningType::Long_Pause
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1316] send warning.itm via warning
Q [1317] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause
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
P [1317] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Long_Pause
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1319] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1321] << I[[log_fault::itm::value::warning,now]] = WarningType::Long_Pause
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
P [1321] << I[[log_fault::itm::value::warning,now]] = WarningType::Long_Pause
                and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
S [1323] send log_fault.itm via log_fault
Q [1324] << I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>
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
P [1324] << (I[[iPCA_Assertions::LONG_PAUSE,now]] = true)
            and (not (I[[pumping_mode::itm::value,now]] = PumpingMode::Off)) >>
S [1325] send new AadlEvent() via pump_at_KVO_rate
Q [709] << true >>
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
P [1330] << (basal_overinfusion@now and (exists v~Item that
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
S [1335] accept AadlEvent via basal_overinfusion
Q [1336] << basal_overinfusion@now >>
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
P [1336] << basal_overinfusion@now >>
S [1337] send new AadlEvent() via pump_at_KVO_rate
Q [1338] << basal_overinfusion@now >>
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
P [1338] << basal_overinfusion@now
            and (not (I[[Alarm_Thread::issued_basal_over,now]] = true)) >>
S [1340] assign currentAlarm := iPCA_Types::AlarmType::basal_overinfusion
Q [1341] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion >>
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
P [1341] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion >>
S [1343] assign alarm.itm.value := iPCA_Types::AlarmType::basal_overinfusion
Q [1344] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion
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
P [1344] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion
                and I[[alarm::itm::value,now]] = AlarmType::basal_overinfusion >>
S [1347] send alarm.itm via alarm
Q [1348] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion >>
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
P [1348] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion >>
S [1350] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1352] << I[[log_fault::itm::value::alarm,now]] = AlarmType::basal_overinfusion >>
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
P [1352] << I[[log_fault::itm::value::alarm,now]] = AlarmType::basal_overinfusion >>
S [1354] send log_fault.itm via log_fault
Q [1355] << I[[log_fault::itm::value::alarm,now]] = AlarmType::basal_overinfusion >>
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
P [1355] << I[[log_fault::itm::value::alarm,now]] = AlarmType::basal_overinfusion >>
S [1357] assign issued_basal_over := true
Q [709] << true >>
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
P [1363] << (bolus_overinfusion@now and (exists v~Item that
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
S [1368] accept AadlEvent via bolus_overinfusion
Q [1369] << bolus_overinfusion@now >>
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
P [1369] << bolus_overinfusion@now >>
S [1370] send new AadlEvent() via pump_at_KVO_rate
Q [1371] << bolus_overinfusion@now >>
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
P [1371] << bolus_overinfusion@now
            and (not (I[[Alarm_Thread::issued_bolus_over,now]] = true)) >>
S [1373] assign currentAlarm := iPCA_Types::AlarmType::bolus_overinfusion
Q [1374] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion >>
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
P [1374] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion >>
S [1376] assign alarm.itm.value := iPCA_Types::AlarmType::bolus_overinfusion
Q [1377] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion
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
P [1377] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion
                and I[[alarm::itm::value,now]] = AlarmType::bolus_overinfusion >>
S [1380] send alarm.itm via alarm
Q [1381] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion >>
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
P [1381] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion >>
S [1383] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1385] << I[[log_fault::itm::value::alarm,now]] = AlarmType::bolus_overinfusion >>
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
P [1385] << I[[log_fault::itm::value::alarm,now]] = AlarmType::bolus_overinfusion >>
S [1387] send log_fault.itm via log_fault
Q [1388] << I[[log_fault::itm::value::alarm,now]] = AlarmType::bolus_overinfusion >>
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
P [1388] << I[[log_fault::itm::value::alarm,now]] = AlarmType::bolus_overinfusion >>
S [1390] assign issued_bolus_over := true
Q [709] << true >>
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
P [1396] << (square_bolus_overinfusion@now and (exists v~Item that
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
S [1401] accept AadlEvent via square_bolus_overinfusion
Q [1402] << square_bolus_overinfusion@now >>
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
P [1402] << square_bolus_overinfusion@now >>
S [1403] send new AadlEvent() via pump_at_KVO_rate
Q [1404] << square_bolus_overinfusion@now >>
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
P [1404] << square_bolus_overinfusion@now
            and (not (I[[Alarm_Thread::issued_square_bolus_over,now]] = true)) >>
S [1406] assign currentAlarm := iPCA_Types::AlarmType::square_bolus_overinfusion
Q [1407] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion >>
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
P [1407] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion >>
S [1409] assign alarm.itm.value := iPCA_Types::AlarmType::square_bolus_overinfusion
Q [1410] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion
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
P [1410] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion
                and I[[alarm::itm::value,now]] = AlarmType::square_bolus_overinfusion >>
S [1413] send alarm.itm via alarm
Q [1414] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion >>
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
P [1414] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion >>
S [1416] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1418] << I[[log_fault::itm::value::alarm,now]] = AlarmType::square_bolus_overinfusion >>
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
P [1418] << I[[log_fault::itm::value::alarm,now]] = AlarmType::square_bolus_overinfusion >>
S [1420] send log_fault.itm via log_fault
Q [1421] << I[[log_fault::itm::value::alarm,now]] = AlarmType::square_bolus_overinfusion >>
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
P [1421] << I[[log_fault::itm::value::alarm,now]] = AlarmType::square_bolus_overinfusion >>
S [1423] assign issued_square_bolus_over := true
Q [709] << true >>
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
P [1429] << (basal_underinfusion@now and (exists v~Item that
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
S [1434] accept AadlEvent via basal_underinfusion
Q [1435] << basal_underinfusion@now >>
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
P [1435] << basal_underinfusion@now
            and (not (I[[Alarm_Thread::issued_basal_under,now]] = true)) >>
S [1437] assign currentWarning := iPCA_Types::WarningType::basal_underinfusion
Q [1438] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion >>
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
P [1438] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion >>
S [1440] assign warning.itm.value := iPCA_Types::WarningType::basal_underinfusion
Q [1441] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion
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
P [1441] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion
                and I[[warning::itm::value,now]] = WarningType::basal_underinfusion >>
S [1444] send warning.itm via warning
Q [1445] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion >>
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
P [1445] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion >>
S [1447] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1449] << I[[log_fault::itm::value::warning,now]] = WarningType::basal_underinfusion >>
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
P [1449] << I[[log_fault::itm::value::warning,now]] = WarningType::basal_underinfusion >>
S [1451] send log_fault.itm via log_fault
Q [1452] << I[[log_fault::itm::value::warning,now]] = WarningType::basal_underinfusion >>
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
P [1452] << I[[log_fault::itm::value::warning,now]] = WarningType::basal_underinfusion >>
S [1454] assign issued_basal_under := true
Q [709] << true >>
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
P [1460] << (bolus_underinfusion@now and (exists v~Item that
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
S [1465] accept AadlEvent via bolus_underinfusion
Q [1466] << bolus_underinfusion@now >>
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
P [1466] << bolus_underinfusion@now
            and (not (I[[Alarm_Thread::issued_bolus_under,now]] = true)) >>
S [1468] assign currentWarning := iPCA_Types::WarningType::bolus_underinfusion
Q [1469] << I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion >>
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
P [1469] << I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion >>
S [1471] assign warning.itm.value := iPCA_Types::WarningType::bolus_underinfusion
Q [1472] << I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion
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
P [1472] << I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion
                and I[[warning::itm::value,now]] = WarningType::bolus_underinfusion >>
S [1475] send warning.itm via warning
Q [1476] << I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion >>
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
P [1476] << I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion >>
S [1478] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1480] << I[[log_fault::itm::value::warning,now]] = WarningType::bolus_underinfusion >>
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
P [1480] << I[[log_fault::itm::value::warning,now]] = WarningType::bolus_underinfusion >>
S [1482] send log_fault.itm via log_fault
Q [1483] << I[[log_fault::itm::value::warning,now]] = WarningType::bolus_underinfusion >>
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
P [1483] << I[[log_fault::itm::value::warning,now]] = WarningType::bolus_underinfusion >>
S [1485] assign issued_bolus_under := true
Q [709] << true >>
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
P [1491] << (square_bolus_underinfusion@now and (exists v~Item that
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
S [1496] accept AadlEvent via square_bolus_underinfusion
Q [1497] << square_bolus_underinfusion@now >>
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
P [1497] << square_bolus_underinfusion@now
            and (not (I[[Alarm_Thread::issued_square_bolus_under,now]] = true)) >>
S [1499] assign currentWarning := iPCA_Types::WarningType::square_bolus_underinfusion
Q [1500] << I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion >>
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
P [1500] << I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion >>
S [1502] assign warning.itm.value := iPCA_Types::WarningType::square_bolus_underinfusion
Q [1503] << I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion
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
P [1503] << I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion
                and I[[warning::itm::value,now]] = WarningType::square_bolus_underinfusion >>
S [1506] send warning.itm via warning
Q [1507] << I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion >>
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
P [1507] << I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion >>
S [1509] assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime))
Q [1511] << I[[log_fault::itm::value::warning,now]] = WarningType::square_bolus_underinfusion >>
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
P [1511] << I[[log_fault::itm::value::warning,now]] = WarningType::square_bolus_underinfusion >>
S [1513] send log_fault.itm via log_fault
Q [1514] << I[[log_fault::itm::value::warning,now]] = WarningType::square_bolus_underinfusion >>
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
P [1514] << I[[log_fault::itm::value::warning,now]] = WarningType::square_bolus_underinfusion >>
S [1516] assign issued_square_bolus_under := true
Q [709] << true >>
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
P [1522] << (cp_reset_alarm@now and (exists v~Item that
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
S [1527] accept AadlEvent via cp_reset_alarm
Q [710] << true >>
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
P [1532] << (stop_button_pressed@now and (exists v~Item that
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
S [1537] accept AadlEvent via stop_button_pressed
Q [710] << true >>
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
P [1542] << true >>
S [1546] assign currentAlarm := iPCA_Types::AlarmType::No_Alarm
Q [1547] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm >>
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
P [1547] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm >>
S [1549] assign currentWarning := iPCA_Types::WarningType::No_Warning
Q [1550] << I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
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
P [1550] << I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
S [1552] assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm
Q [1553] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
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
P [1553] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
S [1555] send alarm.itm via alarm
Q [1556] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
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
P [1556] << I[[alarm::itm::value,now]] = AlarmType::No_Alarm >>
S [1558] assign warning.itm.value := iPCA_Types::WarningType::No_Warning
Q [1559] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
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
P [1559] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
S [1561] send warning.itm via warning
Q [1562] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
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
P [1562] << I[[warning::itm::value,now]] = WarningType::No_Warning >>
S [1564] assign issued_max_dose := false
Q [1565] << I[[Alarm_Thread::issued_max_dose,now]] = false >>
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
P [1565] << I[[Alarm_Thread::issued_max_dose,now]] = false >>
S [1566] assign issued_defective_battery := false
Q [1567] << I[[Alarm_Thread::issued_defective_battery,now]] = false >>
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
P [1567] << I[[Alarm_Thread::issued_defective_battery,now]] = false >>
S [1569] assign issued_low_battery := false
Q [1570] << I[[Alarm_Thread::issued_low_battery,now]] = false >>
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
P [1570] << I[[Alarm_Thread::issued_low_battery,now]] = false >>
S [1572] assign issued_voltage_oor := false
Q [1573] << I[[Alarm_Thread::issued_voltage_oor,now]] = false >>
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
P [1573] << I[[Alarm_Thread::issued_voltage_oor,now]] = false >>
S [1575] assign issued_supply_failure := false
Q [1576] << I[[Alarm_Thread::issued_supply_failure,now]] = false >>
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
P [1576] << I[[Alarm_Thread::issued_supply_failure,now]] = false >>
S [1578] assign issued_battery_backup := false
Q [1579] << I[[Alarm_Thread::issued_battery_backup,now]] = false >>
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
P [1579] << I[[Alarm_Thread::issued_battery_backup,now]] = false >>
S [1581] assign issued_basal_over := false
Q [1582] << I[[Alarm_Thread::issued_basal_over,now]] = false >>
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
P [1582] << I[[Alarm_Thread::issued_basal_over,now]] = false >>
S [1584] assign issued_bolus_over := false
Q [1585] << I[[Alarm_Thread::issued_bolus_over,now]] = false >>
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
P [1585] << I[[Alarm_Thread::issued_bolus_over,now]] = false >>
S [1587] assign issued_square_bolus_over := false
Q [1588] << I[[Alarm_Thread::issued_square_bolus_over,now]] = false >>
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
P [1588] << I[[Alarm_Thread::issued_square_bolus_over,now]] = false >>
S [1590] assign issued_basal_under := false
Q [1591] << I[[Alarm_Thread::issued_basal_under,now]] = false >>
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
P [1591] << I[[Alarm_Thread::issued_basal_under,now]] = false >>
S [1593] assign issued_bolus_under := false
Q [1594] << I[[Alarm_Thread::issued_bolus_under,now]] = false >>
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
P [1594] << I[[Alarm_Thread::issued_bolus_under,now]] = false >>
S [1596] assign issued_square_bolus_under := false
Q [709] << true >>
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
P [1601] << (quit@now and (exists v~Item that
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
S [1606] accept AadlEvent via quit
Q [1607] << quit@now >>
```

Reduced in `AT_2` (its obligations derived from `Alarm_Thread.i::quit_normal.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end AT_1.Alarm_Thread.i
