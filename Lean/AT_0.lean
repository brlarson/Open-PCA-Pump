import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# AT_0:  verification conditions of ../iPCA_Operation_Threads.sysml, ../BLESS_Types.sysml, ../Physical_Types.sysml, ../Platform/Abstract_Devices.sysml, ../Platform/Buses.sysml, ../Platform/CPAL.sysml, ../Platform/Communications.sysml, ../Platform/Device_Drivers.sysml, ../Platform/Feature_Groups.sysml, ../Platform/Functional.sysml, ../Platform/Hardware.sysml, ../Platform/Human_Machine_Interface.sysml, ../Platform/Logging.sysml, ../Platform/Operation.sysml, ../Platform/Peripherals.sysml, ../Platform/Platform.sysml, ../Platform/Platform_Properties.sysml, ../Platform/Safety.sysml, ../Platform/Security.sysml, ../Platform/Separation.sysml, ../Platform/Services.sysml, ../Platform/Storage_Services.sysml, ../iPCA_Assertions.sysml, ../iPCA_Boss.sysml, ../iPCA_Buses.sysml, ../iPCA_Communication.sysml, ../iPCA_Context.sysml, ../iPCA_Control_Panel.sysml, ../iPCA_Drug_Library.sysml, ../iPCA_Feature_Groups.sysml, ../iPCA_HMI.sysml, ../iPCA_Hardware.sysml, ../iPCA_Hazard_Sets.sysml, ../iPCA_Medical_Device.sysml, ../iPCA_Operation.sysml, ../iPCA_Peripherals.sysml, ../iPCA_Power.sysml, ../iPCA_Properties.sysml, ../iPCA_Safety.sysml, ../iPCA_Security.sysml, ../iPCA_Services.sysml, ../iPCA_Types.sysml

Generated from `AT_0.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace AT_0.Alarm_Thread.i

/-! ### Alarm_Thread.i::go

Alarm_Thread.i: <<M(powerOn) and x>> A <<M(normal)>> for go: powerOn-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [672] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and I[[iPCA_Assertions::NO_ALARM,now]] = true
               and I[[iPCA_Assertions::NO_WARNING,now]] = true >>
S [684] // BLESS's concurrent composition (&):  a fork of disjoint branches
                first start;
                then fork concurrently;
                  then alarm_out;
                  then warning_out;
                action alarm_out {
                  first start;
                  then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                    @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                      "AlarmType::No_Alarm >>";} }
                  then send alarm.itm via alarm;
                  then done;
                }
                action warning_out {
                  first start;
                  then assign warning.itm.value := iPCA_Types::WarningType::No_Warning {
                    @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                      "WarningType::No_Warning >>";} }
                  then send warning.itm via warning;
                  then done;
                }
                first alarm_out then joined;
                first warning_out then joined;
                join joined;
                then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::go`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::md

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for md: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [716] first start;
        then accept AadlEvent via max_dose_warning {
          @Assert{k=AssertKind::post; f="<< max_dose_warning@now >>";} }
        then send new AadlEvent() via pump_at_KVO_rate {
          @Assert{k=AssertKind::post; f="<< max_dose_warning@now >>";} }
        then if not issued_max_dose {
          assign currentWarning := iPCA_Types::WarningType::at_max_drug_per_hour {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::at_max_drug_per_hour >>";} }
          then assign warning.itm.value := iPCA_Types::WarningType::at_max_drug_per_hour {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::at_max_drug_per_hour and "+
              "I[[warning::itm::value,now]] = WarningType::at_max_drug_per_hour >>";} }
          then send warning.itm via warning {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
              "WarningType::at_max_drug_per_hour >>";} }
          then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime)) {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
              "WarningType::at_max_drug_per_hour >>";} }
          then send log_fault.itm via log_fault {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
              "WarningType::at_max_drug_per_hour >>";} }
          then assign issued_max_dose := true;
        }
        then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::md`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bw

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for bw: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [749] first start;
        then accept AadlEvent via bolus_withheld {
          @Assert{k=AssertKind::post; f="<< bolus_withheld@now >>";} }
        then assign currentWarning := iPCA_Types::WarningType::at_max_drug_per_hour {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::at_max_drug_per_hour >>";} }
        then assign warning.itm.value := iPCA_Types::WarningType::at_max_drug_per_hour {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::at_max_drug_per_hour and "+
            "I[[warning::itm::value,now]] = WarningType::at_max_drug_per_hour >>";} }
        then send warning.itm via warning {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::at_max_drug_per_hour >>";} }
        then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime)) {
          @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
            "WarningType::at_max_drug_per_hour >>";} }
        then send log_fault.itm via log_fault;
        then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::bw`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::hlv

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for hlv: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [775] first start;
        then accept AadlEvent via hard_limit_violation {
          @Assert{k=AssertKind::post; f="<< hard_limit_violation@now >>";} }
        then assign currentWarning := iPCA_Types::WarningType::hard_limit_violated {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::hard_limit_violated >>";} }
        then assign warning.itm.value := iPCA_Types::WarningType::hard_limit_violated {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::hard_limit_violated and "+
            "I[[warning::itm::value,now]] = WarningType::hard_limit_violated >>";} }
        then send warning.itm via warning {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::hard_limit_violated >>";} }
        then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime)) {
          @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
            "WarningType::hard_limit_violated >>";} }
        then send log_fault.itm via log_fault;
        then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::hlv`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dnl

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for dnl: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [801] first start;
        then accept AadlEvent via drug_not_in_library {
          @Assert{k=AssertKind::post; f="<< drug_not_in_library@now >>";} }
        then assign currentWarning := iPCA_Types::WarningType::drug_not_in_library {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::drug_not_in_library >>";} }
        then assign warning.itm.value := iPCA_Types::WarningType::drug_not_in_library {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::drug_not_in_library and "+
            "I[[warning::itm::value,now]] = WarningType::drug_not_in_library >>";} }
        then send warning.itm via warning {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::drug_not_in_library >>";} }
        then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime)) {
          @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
            "WarningType::drug_not_in_library >>";} }
        then send log_fault.itm via log_fault;
        then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::dnl`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sec

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for sec: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [827] first start;
        then accept AadlEvent via security_fault {
          @Assert{k=AssertKind::post; f="<< security_fault@now >>";} }
        then assign currentWarning := iPCA_Types::WarningType::Security_Fault {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::Security_Fault >>";} }
        then assign warning.itm.value := iPCA_Types::WarningType::Security_Fault {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::Security_Fault and "+
            "I[[warning::itm::value,now]] = WarningType::Security_Fault >>";} }
        then send warning.itm via warning {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::Security_Fault >>";} }
        then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime)) {
          @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
            "WarningType::Security_Fault >>";} }
        then send log_fault.itm via log_fault;
        then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::sec`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for er: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [853] first start;
        then accept AadlEvent via empty_res {
          @Assert{k=AssertKind::post; f="<< empty_res@now >>";} }
        then send new AadlEvent() via stop_pumping_completely {
          @Assert{k=AssertKind::post; f="<< empty_res@now >>";} }
        then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
            "AlarmType::Empty_Reservoir >>";} }
        then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
            "AlarmType::Empty_Reservoir and "+
            "I[[alarm::itm::value,now]] = AlarmType::Empty_Reservoir >>";} }
        then send alarm.itm via alarm {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
            "AlarmType::Empty_Reservoir >>";} }
        then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime)) {
          @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
            "AlarmType::Empty_Reservoir >>";} }
        then send log_fault.itm via log_fault;
        then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::er`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lr

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for lr: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [881] first start;
        then accept AadlEvent via low_res {
          @Assert{k=AssertKind::post; f="<< low_res@now >>";} }
        then send new AadlEvent() via pump_at_KVO_rate {
          @Assert{k=AssertKind::post; f="<< low_res@now >>";} }
        then assign currentWarning := iPCA_Types::WarningType::Low_Reservoir {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::Low_Reservoir >>";} }
        then assign warning.itm.value := iPCA_Types::WarningType::Low_Reservoir {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::Low_Reservoir and "+
            "I[[warning::itm::value,now]] = WarningType::Low_Reservoir >>";} }
        then send warning.itm via warning {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::Low_Reservoir >>";} }
        then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime)) {
          @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
            "WarningType::Low_Reservoir >>";} }
        then send log_fault.itm via log_fault;
        then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::lr`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::pf

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for pf: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [909] first start;
        then accept AadlEvent via priming_failure {
          @Assert{k=AssertKind::post; f="<< priming_failure@now >>";} }
        then assign currentWarning := iPCA_Types::WarningType::Priming_Failure {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::Priming_Failure >>";} }
        then assign warning.itm.value := iPCA_Types::WarningType::Priming_Failure {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::Priming_Failure and "+
            "I[[warning::itm::value,now]] = WarningType::Priming_Failure >>";} }
        then send warning.itm via warning {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::Priming_Failure >>";} }
        then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime)) {
          @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
            "WarningType::Priming_Failure >>";} }
        then send log_fault.itm via log_fault;
        then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::pf`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for ph: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [935] first start;
        then accept AadlEvent via pump_hpt {
          @Assert{k=AssertKind::post; f="<< pump_hpt@now >>";} }
        then send new AadlEvent() via stop_pumping_completely {
          @Assert{k=AssertKind::post; f="<< pump_hpt@now >>";} }
        then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
            "AlarmType::Pump_Overheated >>";} }
        then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
            "AlarmType::Pump_Overheated and "+
            "I[[alarm::itm::value,now]] = AlarmType::Pump_Overheated >>";} }
        then send alarm.itm via alarm {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
            "AlarmType::Pump_Overheated >>";} }
        then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
          currentAlarm, currentWarning, seconds(localClock.currentTime)) {
          @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
            "AlarmType::Pump_Overheated >>";} }
        then send log_fault.itm via log_fault;
        then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::ph`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for d: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [963] first start;
        then accept AadlEvent via defective_btty {
          @Assert{k=AssertKind::post; f="<< defective_btty@now >>";} }
        then if not issued_defective_battery {
          assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Defective_Battery >>";} }
          then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Defective_Battery and "+
              "I[[alarm::itm::value,now]] = AlarmType::Defective_Battery >>";} }
          then send alarm.itm via alarm {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Defective_Battery >>";} }
          then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime)) {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
              "AlarmType::Defective_Battery >>";} }
          then send log_fault.itm via log_fault {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
              "AlarmType::Defective_Battery >>";} }
          then assign issued_defective_battery := true;
        }
        then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::d`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::btlo

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for btlo: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [994] first start;
        then accept AadlEvent via low_battery_warning {
          @Assert{k=AssertKind::post; f="<< low_battery_warning@now >>";} }
        then send new AadlEvent() via pump_at_KVO_rate {
          @Assert{k=AssertKind::post; f="<< low_battery_warning@now >>";} }
        then if not issued_low_battery {
          assign currentAlarm := iPCA_Types::AlarmType::Low_Battery {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Low_Battery >>";} }
          then assign alarm.itm.value := iPCA_Types::AlarmType::Low_Battery {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Low_Battery and "+
              "I[[alarm::itm::value,now]] = AlarmType::Low_Battery >>";} }
          then send alarm.itm via alarm {
            @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
              "AlarmType::Low_Battery >>";} }
          then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
            currentAlarm, currentWarning, seconds(localClock.currentTime)) {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
              "AlarmType::Low_Battery >>";} }
          then send log_fault.itm via log_fault {
            @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
              "AlarmType::Low_Battery >>";} }
          then assign issued_low_battery := true;
        }
        then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::btlo`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::voo

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for voo: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1027] first start;
         then accept AadlEvent via voltage_oor {
           @Assert{k=AssertKind::post; f="<< voltage_oor@now >>";} }
         then if not issued_voltage_oor {
           assign currentWarning := iPCA_Types::WarningType::voltage_oor {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
               "WarningType::voltage_oor >>";} }
           then assign warning.itm.value := iPCA_Types::WarningType::voltage_oor {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
               "WarningType::voltage_oor and "+
               "I[[warning::itm::value,now]] = WarningType::voltage_oor >>";} }
           then send warning.itm via warning {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
               "WarningType::voltage_oor >>";} }
           then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime)) {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
               "WarningType::voltage_oor >>";} }
           then send log_fault.itm via log_fault {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
               "WarningType::voltage_oor >>";} }
           then assign issued_voltage_oor := true;
         }
         then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::voo`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::psf

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for psf: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1058] first start;
         then accept AadlEvent via supply_failure {
           @Assert{k=AssertKind::post; f="<< supply_failure@now >>";} }
         then if not issued_supply_failure {
           assign currentAlarm := iPCA_Types::AlarmType::Power_Supply_Failure {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
               "AlarmType::Power_Supply_Failure >>";} }
           then assign alarm.itm.value := iPCA_Types::AlarmType::Power_Supply_Failure {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
               "AlarmType::Power_Supply_Failure and "+
               "I[[alarm::itm::value,now]] = AlarmType::Power_Supply_Failure >>";} }
           then send alarm.itm via alarm {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
               "AlarmType::Power_Supply_Failure >>";} }
           then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime)) {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
               "AlarmType::Power_Supply_Failure >>";} }
           then send log_fault.itm via log_fault {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
               "AlarmType::Power_Supply_Failure >>";} }
           then assign issued_supply_failure := true;
         }
         then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::psf`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bbu

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for bbu: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1089] first start;
         then accept AadlEvent via battery_backup {
           @Assert{k=AssertKind::post; f="<< battery_backup@now >>";} }
         then if not issued_battery_backup {
           assign currentWarning := iPCA_Types::WarningType::Battery_Backup {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
               "WarningType::Battery_Backup >>";} }
           then assign warning.itm.value := iPCA_Types::WarningType::Battery_Backup {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
               "WarningType::Battery_Backup and "+
               "I[[warning::itm::value,now]] = WarningType::Battery_Backup >>";} }
           then send warning.itm via warning {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
               "WarningType::Battery_Backup >>";} }
           then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime)) {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
               "WarningType::Battery_Backup >>";} }
           then send log_fault.itm via log_fault {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
               "WarningType::Battery_Backup >>";} }
           then assign issued_battery_backup := true;
         }
         then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::bbu`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::np

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for np: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1120] first start;
         then accept AadlEvent via no_power {
           @Assert{k=AssertKind::post; f="<< no_power@now >>";} }
         then send new AadlEvent() via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< no_power@now >>";} }
         then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::np`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::uso

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for uso: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1133] first start;
         then accept AadlEvent via upstream_occlusion {
           @Assert{k=AssertKind::post; f="<< upstream_occlusion@now >>";} }
         then send new AadlEvent() via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< upstream_occlusion@now >>";} }
         then assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
             "AlarmType::upstream_occlusion >>";} }
         then assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
             "AlarmType::upstream_occlusion and "+
             "I[[alarm::itm::value,now]] = AlarmType::upstream_occlusion >>";} }
         then send alarm.itm via alarm {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
             "AlarmType::upstream_occlusion >>";} }
         then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime)) {
           @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
             "AlarmType::upstream_occlusion >>";} }
         then send log_fault.itm via log_fault;
         then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::uso`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dso

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for dso: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1161] first start;
         then accept AadlEvent via downstream_occlusion {
           @Assert{k=AssertKind::post; f="<< downstream_occlusion@now >>";} }
         then send new AadlEvent() via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< downstream_occlusion@now >>";} }
         then assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
             "AlarmType::downstream_occlusion >>";} }
         then assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
             "AlarmType::downstream_occlusion and "+
             "I[[alarm::itm::value,now]] = AlarmType::downstream_occlusion >>";} }
         then send alarm.itm via alarm {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
             "AlarmType::downstream_occlusion >>";} }
         then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime)) {
           @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
             "AlarmType::downstream_occlusion >>";} }
         then send log_fault.itm via log_fault;
         then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::dso`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bub

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for bub: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1189] first start;
         then accept AadlEvent via bubble {
           @Assert{k=AssertKind::post; f="<< bubble@now >>";} }
         then send new AadlEvent() via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< bubble@now >>";} }
         then assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
             "AlarmType::Air_In_Line >>";} }
         then assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
             "AlarmType::Air_In_Line and "+
             "I[[alarm::itm::value,now]] = AlarmType::Air_In_Line >>";} }
         then send alarm.itm via alarm {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
             "AlarmType::Air_In_Line >>";} }
         then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime)) {
           @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
             "AlarmType::Air_In_Line >>";} }
         then send log_fault.itm via log_fault;
         then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::bub`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::door

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for door: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1217] first start;
         then accept AadlEvent via door_opened {
           @Assert{k=AssertKind::post; f="<< door_opened@now >>";} }
         then if pumping_mode.itm.value != iPCA_Types::PumpingMode::Off {
           assign currentAlarm := iPCA_Types::AlarmType::Open_Door {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
               "AlarmType::Open_Door >>";} }
           then assign alarm.itm.value := iPCA_Types::AlarmType::Open_Door {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
               "AlarmType::Open_Door and "+
               "I[[alarm::itm::value,now]] = AlarmType::Open_Door >>";} }
           then send alarm.itm via alarm {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
               "AlarmType::Open_Door >>";} }
           then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime)) {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
               "AlarmType::Open_Door >>";} }
           then send log_fault.itm via log_fault;
         }
         then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::door`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ass

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for ass: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1245] first start;
         then accept AadlEvent via alert_stop_start {
           @Assert{k=AssertKind::post; f="<< alert_stop_start@now >>";} }
         then send new AadlEvent() via stop_pumping_completely {
           @Assert{k=AssertKind::post; f="<< alert_stop_start@now >>";} }
         then assign currentAlarm := iPCA_Types::AlarmType::Alert_Stop_Start {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
             "AlarmType::Alert_Stop_Start >>";} }
         then assign alarm.itm.value := iPCA_Types::AlarmType::Alert_Stop_Start {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
             "AlarmType::Alert_Stop_Start and "+
             "I[[alarm::itm::value,now]] = AlarmType::Alert_Stop_Start >>";} }
         then send alarm.itm via alarm {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
             "AlarmType::Alert_Stop_Start >>";} }
         then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime)) {
           @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
             "AlarmType::Alert_Stop_Start >>";} }
         then send log_fault.itm via log_fault;
         then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::ass`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lp

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for lp: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1273] first start;
         then accept AadlEvent via long_pause {
           @Assert{k=AssertKind::post; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
         then assign currentWarning := iPCA_Types::WarningType::Long_Pause {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
             "WarningType::Long_Pause and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
         then assign warning.itm.value := iPCA_Types::WarningType::Long_Pause {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
             "WarningType::Long_Pause and "+
             "I[[warning::itm::value,now]] = WarningType::Long_Pause and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
         then send warning.itm via warning {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
             "WarningType::Long_Pause and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
         then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
           currentAlarm, currentWarning, seconds(localClock.currentTime)) {
           @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
             "WarningType::Long_Pause and I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
         then send log_fault.itm via log_fault {
           @Assert{k=AssertKind::post; f="<< I[[iPCA_Assertions::LONG_PAUSE,now]] = true >>";} }
         then if pumping_mode.itm.value != iPCA_Types::PumpingMode::Off { send new AadlEvent() via pump_at_KVO_rate; }
         then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::lp`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::baso

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for baso: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1301] first start;
         then accept AadlEvent via basal_overinfusion {
           @Assert{k=AssertKind::post; f="<< basal_overinfusion@now >>";} }
         then send new AadlEvent() via pump_at_KVO_rate {
           @Assert{k=AssertKind::post; f="<< basal_overinfusion@now >>";} }
         then if not issued_basal_over {
           assign currentAlarm := iPCA_Types::AlarmType::basal_overinfusion {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
               "AlarmType::basal_overinfusion >>";} }
           then assign alarm.itm.value := iPCA_Types::AlarmType::basal_overinfusion {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
               "AlarmType::basal_overinfusion and "+
               "I[[alarm::itm::value,now]] = AlarmType::basal_overinfusion >>";} }
           then send alarm.itm via alarm {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
               "AlarmType::basal_overinfusion >>";} }
           then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime)) {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
               "AlarmType::basal_overinfusion >>";} }
           then send log_fault.itm via log_fault {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
               "AlarmType::basal_overinfusion >>";} }
           then assign issued_basal_over := true;
         }
         then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::baso`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolo

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for bolo: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1334] first start;
         then accept AadlEvent via bolus_overinfusion {
           @Assert{k=AssertKind::post; f="<< bolus_overinfusion@now >>";} }
         then send new AadlEvent() via pump_at_KVO_rate {
           @Assert{k=AssertKind::post; f="<< bolus_overinfusion@now >>";} }
         then if not issued_bolus_over {
           assign currentAlarm := iPCA_Types::AlarmType::bolus_overinfusion {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
               "AlarmType::bolus_overinfusion >>";} }
           then assign alarm.itm.value := iPCA_Types::AlarmType::bolus_overinfusion {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
               "AlarmType::bolus_overinfusion and "+
               "I[[alarm::itm::value,now]] = AlarmType::bolus_overinfusion >>";} }
           then send alarm.itm via alarm {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
               "AlarmType::bolus_overinfusion >>";} }
           then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime)) {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
               "AlarmType::bolus_overinfusion >>";} }
           then send log_fault.itm via log_fault {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
               "AlarmType::bolus_overinfusion >>";} }
           then assign issued_bolus_over := true;
         }
         then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::bolo`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbo

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for sbo: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1367] first start;
         then accept AadlEvent via square_bolus_overinfusion {
           @Assert{k=AssertKind::post; f="<< square_bolus_overinfusion@now >>";} }
         then send new AadlEvent() via pump_at_KVO_rate {
           @Assert{k=AssertKind::post; f="<< square_bolus_overinfusion@now >>";} }
         then if not issued_square_bolus_over {
           assign currentAlarm := iPCA_Types::AlarmType::square_bolus_overinfusion {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
               "AlarmType::square_bolus_overinfusion >>";} }
           then assign alarm.itm.value := iPCA_Types::AlarmType::square_bolus_overinfusion {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
               "AlarmType::square_bolus_overinfusion and "+
               "I[[alarm::itm::value,now]] = AlarmType::square_bolus_overinfusion >>";} }
           then send alarm.itm via alarm {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
               "AlarmType::square_bolus_overinfusion >>";} }
           then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime)) {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
               "AlarmType::square_bolus_overinfusion >>";} }
           then send log_fault.itm via log_fault {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::alarm,now]] = "+
               "AlarmType::square_bolus_overinfusion >>";} }
           then assign issued_square_bolus_over := true;
         }
         then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::sbo`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::basu

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for basu: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1400] first start;
         then accept AadlEvent via basal_underinfusion {
           @Assert{k=AssertKind::post; f="<< basal_underinfusion@now >>";} }
         then if not issued_basal_under {
           assign currentWarning := iPCA_Types::WarningType::basal_underinfusion {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
               "WarningType::basal_underinfusion >>";} }
           then assign warning.itm.value := iPCA_Types::WarningType::basal_underinfusion {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
               "WarningType::basal_underinfusion and "+
               "I[[warning::itm::value,now]] = WarningType::basal_underinfusion >>";} }
           then send warning.itm via warning {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
               "WarningType::basal_underinfusion >>";} }
           then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime)) {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
               "WarningType::basal_underinfusion >>";} }
           then send log_fault.itm via log_fault {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
               "WarningType::basal_underinfusion >>";} }
           then assign issued_basal_under := true;
         }
         then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::basu`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolu

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for bolu: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1431] first start;
         then accept AadlEvent via bolus_underinfusion {
           @Assert{k=AssertKind::post; f="<< bolus_underinfusion@now >>";} }
         then if not issued_bolus_under {
           assign currentWarning := iPCA_Types::WarningType::bolus_underinfusion {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
               "WarningType::bolus_underinfusion >>";} }
           then assign warning.itm.value := iPCA_Types::WarningType::bolus_underinfusion {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
               "WarningType::bolus_underinfusion and "+
               "I[[warning::itm::value,now]] = WarningType::bolus_underinfusion >>";} }
           then send warning.itm via warning {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
               "WarningType::bolus_underinfusion >>";} }
           then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime)) {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
               "WarningType::bolus_underinfusion >>";} }
           then send log_fault.itm via log_fault {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
               "WarningType::bolus_underinfusion >>";} }
           then assign issued_bolus_under := true;
         }
         then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::bolu`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbu

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for sbu: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1462] first start;
         then accept AadlEvent via square_bolus_underinfusion {
           @Assert{k=AssertKind::post; f="<< square_bolus_underinfusion@now >>";} }
         then if not issued_square_bolus_under {
           assign currentWarning := iPCA_Types::WarningType::square_bolus_underinfusion {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
               "WarningType::square_bolus_underinfusion >>";} }
           then assign warning.itm.value := iPCA_Types::WarningType::square_bolus_underinfusion {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
               "WarningType::square_bolus_underinfusion and "+
               "I[[warning::itm::value,now]] = WarningType::square_bolus_underinfusion >>";} }
           then send warning.itm via warning {
             @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
               "WarningType::square_bolus_underinfusion >>";} }
           then assign log_fault.itm.value := new iPCA_Types::FaultRecord(
             currentAlarm, currentWarning, seconds(localClock.currentTime)) {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
               "WarningType::square_bolus_underinfusion >>";} }
           then send log_fault.itm via log_fault {
             @Assert{k=AssertKind::post; f="<< I[[log_fault::itm::value::warning,now]] = "+
               "WarningType::square_bolus_underinfusion >>";} }
           then assign issued_square_bolus_under := true;
         }
         then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::sbu`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset

Alarm_Thread.i: <<M(normal) and x>> A <<M(clearing)>> for reset: normal-[x]->clearing{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1493] first start;
         then accept AadlEvent via cp_reset_alarm;
         then done;
Q [677] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::reset`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::stop

Alarm_Thread.i: <<M(normal) and x>> A <<M(clearing)>> for stop: normal-[x]->clearing{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1503] first start;
         then accept AadlEvent via stop_button_pressed;
         then done;
Q [677] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::stop`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::clear

Alarm_Thread.i: <<M(clearing) and x>> A <<M(normal)>> for clear: clearing-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1509] << true >>
S [1512] first start;
         then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
             "AlarmType::No_Alarm >>";} }
         then assign currentWarning := iPCA_Types::WarningType::No_Warning {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
             "WarningType::No_Warning >>";} }
         then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
           @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
             "AlarmType::No_Alarm >>";} }
         then send alarm.itm via alarm {
           @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
             "AlarmType::No_Alarm >>";} }
         then assign warning.itm.value := iPCA_Types::WarningType::No_Warning {
           @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
             "WarningType::No_Warning >>";} }
         then send warning.itm via warning {
           @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
             "WarningType::No_Warning >>";} }
         then assign issued_max_dose := false {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_max_dose,now]] = false >>";} }
         then assign issued_defective_battery := false {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_defective_battery,now]] = "+
             "false >>";} }
         then assign issued_low_battery := false {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_low_battery,now]] = "+
             "false >>";} }
         then assign issued_voltage_oor := false {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_voltage_oor,now]] = "+
             "false >>";} }
         then assign issued_supply_failure := false {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_supply_failure,now]] = "+
             "false >>";} }
         then assign issued_battery_backup := false {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_battery_backup,now]] = "+
             "false >>";} }
         then assign issued_basal_over := false {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_basal_over,now]] = "+
             "false >>";} }
         then assign issued_bolus_over := false {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_bolus_over,now]] = "+
             "false >>";} }
         then assign issued_square_bolus_over := false {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_square_bolus_over,now]] = "+
             "false >>";} }
         then assign issued_basal_under := false {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_basal_under,now]] = "+
             "false >>";} }
         then assign issued_bolus_under := false {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::issued_bolus_under,now]] = "+
             "false >>";} }
         then assign issued_square_bolus_under := false;
         then done;
Q [676] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::clear`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::quit_normal

Alarm_Thread.i: <<M(normal) and x>> A <<M(done_)>> for quit_normal: normal-[x]->done_{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1572] first start;
         then accept AadlEvent via quit {
           @Assert{k=AssertKind::post; f="<< quit@now >>";} }
         then done;
Q [678] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::quit_normal`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end AT_0.Alarm_Thread.i
