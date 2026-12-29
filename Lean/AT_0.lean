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
P [545] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and I[[iPCA_Assertions::NO_ALARM,now]] = true
               and I[[iPCA_Assertions::NO_WARNING,now]] = true >>
S [598] // BLESS's concurrent composition (&):  a fork of disjoint branches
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
Q [550] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::go`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::md

Alarm_Thread.i: <<M(normal) and x>> A <<M(max_dose)>> for md: normal-[x]->max_dose{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (max_dose_warning@now and (exists v~Item that
                                            v in
                                               I[[max_dose_warning::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [629] // BLESS's concurrent composition (&):  a fork of disjoint branches
                first start;
                then accept AadlEvent via max_dose_warning {
                  @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                    "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
                    "WarningType::No_Warning and max_dose_warning@now >>";} }
                then action outputs {
                  first start;
                  then fork concurrently;
                    then warning_var;
                    then warning_out;
                    then kvo;
                  action warning_var {
                    @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                      "WarningType::at_max_drug_per_hour >>";}
                    first start;
                    then assign currentWarning := iPCA_Types::WarningType::at_max_drug_per_hour;
                    then done;
                  }
                  action warning_out {
                    first start;
                    then assign warning.itm.value := iPCA_Types::WarningType::at_max_drug_per_hour {
                      @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                        "WarningType::at_max_drug_per_hour >>";} }
                    then send warning.itm via warning;
                    then done;
                  }
                  action kvo {
                    first start;
                    then send new AadlEvent() via pump_at_KVO_rate;
                    then done;
                  }
                  first warning_var then joined;
                  first warning_out then joined;
                  first kvo then joined;
                  join joined;
                  then done;
                }
                then done;
Q [554] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::md`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bw

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for bw: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (bolus_withheld@now and (exists v~Item that
                                          v in I[[bolus_withheld::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [675] first start;
        then accept AadlEvent via bolus_withheld {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
            "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::No_Warning and bolus_withheld@now >>";} }
        then assign warning.itm.value := iPCA_Types::WarningType::at_max_drug_per_hour {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
            "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::No_Warning and I[[warning::itm::value,now]] = "+
            "WarningType::at_max_drug_per_hour >>";} }
        then send warning.itm via warning;
        then done;
Q [550] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::bw`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_normal

Alarm_Thread.i: <<M(normal) and x>> A <<M(normal)>> for reset_normal: normal-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [694] first start;
        then accept AadlEvent via cp_reset_alarm {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
            "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::No_Warning and cp_reset_alarm@now >>";} }
        then assign warning.itm.value := iPCA_Types::WarningType::No_Warning {
          @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
            "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
            "WarningType::No_Warning and I[[warning::itm::value,now]] = "+
            "WarningType::No_Warning >>";} }
        then send warning.itm via warning;
        then done;
Q [550] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::reset_normal`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::hlv

Alarm_Thread.i: <<M(normal) and x>> A <<M(hard_limit)>> for hlv: normal-[x]->hard_limit{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (hard_limit_violation@now and (exists v~Item that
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
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [712] // BLESS's concurrent composition (&):  a fork of disjoint branches
                first start;
                then accept AadlEvent via hard_limit_violation {
                  @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                    "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
                    "WarningType::No_Warning and hard_limit_violation@now >>";} }
                then action outputs {
                  first start;
                  then fork concurrently;
                    then warning_var;
                    then warning_out;
                  action warning_var {
                    @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                      "WarningType::hard_limit_violated >>";}
                    first start;
                    then assign currentWarning := iPCA_Types::WarningType::hard_limit_violated;
                    then done;
                  }
                  action warning_out {
                    first start;
                    then assign warning.itm.value := iPCA_Types::WarningType::hard_limit_violated {
                      @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                        "WarningType::hard_limit_violated >>";} }
                    then send warning.itm via warning;
                    then done;
                  }
                  first warning_var then joined;
                  first warning_out then joined;
                  join joined;
                  then done;
                }
                then done;
Q [557] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::hlv`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er

Alarm_Thread.i: <<M(normal) and x>> A <<M(empty)>> for er: normal-[x]->empty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (empty_res@now and (exists v~Item that
                                     v in I[[empty_res::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [750] // BLESS's concurrent composition (&):  a fork of disjoint branches
                first start;
                then accept AadlEvent via empty_res {
                  @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                    "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
                    "WarningType::No_Warning and empty_res@now >>";} }
                then action outputs {
                  first start;
                  then fork concurrently;
                    then alarm_var;
                    then alarm_out;
                    then stop;
                  action alarm_var {
                    @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                      "AlarmType::Empty_Reservoir >>";}
                    first start;
                    then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir;
                    then done;
                  }
                  action alarm_out {
                    first start;
                    then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir {
                      @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                        "AlarmType::Empty_Reservoir >>";} }
                    then send alarm.itm via alarm;
                    then done;
                  }
                  action stop {
                    first start;
                    then send new AadlEvent() via stop_pumping_completely;
                    then done;
                  }
                  first alarm_var then joined;
                  first alarm_out then joined;
                  first stop then joined;
                  join joined;
                  then done;
                }
                then done;
Q [560] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::er`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er_low

Alarm_Thread.i: <<M(low) and x>> A <<M(empty)>> for er_low: low-[x]->empty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [563] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir)
           and (empty_res@now and (exists v~Item that
                                     v in I[[empty_res::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(low) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [795] // BLESS's concurrent composition (&):  a fork of disjoint branches
                first start;
                then accept AadlEvent via empty_res {
                  @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                    "WarningType::Low_Reservoir and empty_res@now >>";} }
                then action outputs {
                  first start;
                  then fork concurrently;
                    then alarm_var;
                    then alarm_out;
                    then stop;
                  action alarm_var {
                    @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                      "AlarmType::Empty_Reservoir >>";}
                    first start;
                    then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir;
                    then done;
                  }
                  action alarm_out {
                    first start;
                    then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir {
                      @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                        "AlarmType::Empty_Reservoir >>";} }
                    then send alarm.itm via alarm;
                    then done;
                  }
                  action stop {
                    first start;
                    then send new AadlEvent() via stop_pumping_completely;
                    then done;
                  }
                  first alarm_var then joined;
                  first alarm_out then joined;
                  first stop then joined;
                  join joined;
                  then done;
                }
                then done;
Q [560] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::er_low`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lr

Alarm_Thread.i: <<M(normal) and x>> A <<M(low)>> for lr: normal-[x]->low{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (low_res@now and (exists v~Item that
                                   v in I[[low_res::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [839] // BLESS's concurrent composition (&):  a fork of disjoint branches
                first start;
                then accept AadlEvent via low_res {
                  @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                    "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
                    "WarningType::No_Warning and low_res@now >>";} }
                then action outputs {
                  first start;
                  then fork concurrently;
                    then warning_var;
                    then warning_out;
                  action warning_var {
                    @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                      "WarningType::Low_Reservoir >>";}
                    first start;
                    then assign currentWarning := iPCA_Types::WarningType::Low_Reservoir;
                    then done;
                  }
                  action warning_out {
                    first start;
                    then assign warning.itm.value := iPCA_Types::WarningType::Low_Reservoir {
                      @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                        "WarningType::Low_Reservoir >>";} }
                    then send warning.itm via warning;
                    then done;
                  }
                  first warning_var then joined;
                  first warning_out then joined;
                  join joined;
                  then done;
                }
                then done;
Q [563] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::lr`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::pf

Alarm_Thread.i: <<M(normal) and x>> A <<M(prime_fail)>> for pf: normal-[x]->prime_fail{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (priming_failure@now and (exists v~Item that
                                           v in I[[priming_failure::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [877] // BLESS's concurrent composition (&):  a fork of disjoint branches
                first start;
                then accept AadlEvent via priming_failure {
                  @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                    "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
                    "WarningType::No_Warning and priming_failure@now >>";} }
                then action outputs {
                  first start;
                  then fork concurrently;
                    then warning_var;
                    then warning_out;
                  action warning_var {
                    @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                      "WarningType::Priming_Failure >>";}
                    first start;
                    then assign currentWarning := iPCA_Types::WarningType::Priming_Failure;
                    then done;
                  }
                  action warning_out {
                    first start;
                    then assign warning.itm.value := iPCA_Types::WarningType::Priming_Failure {
                      @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                        "WarningType::Priming_Failure >>";} }
                    then send warning.itm via warning;
                    then done;
                  }
                  first warning_var then joined;
                  first warning_out then joined;
                  join joined;
                  then done;
                }
                then done;
Q [566] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::pf`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph

Alarm_Thread.i: <<M(normal) and x>> A <<M(pump_hot)>> for ph: normal-[x]->pump_hot{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (pump_hpt@now and (exists v~Item that
                                    v in I[[pump_hpt::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [915] // BLESS's concurrent composition (&):  a fork of disjoint branches
                first start;
                then accept AadlEvent via pump_hpt {
                  @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                    "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
                    "WarningType::No_Warning and pump_hpt@now >>";} }
                then action outputs {
                  first start;
                  then fork concurrently;
                    then alarm_var;
                    then alarm_out;
                    then stop;
                  action alarm_var {
                    @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                      "AlarmType::Pump_Overheated >>";}
                    first start;
                    then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated;
                    then done;
                  }
                  action alarm_out {
                    first start;
                    then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated {
                      @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                        "AlarmType::Pump_Overheated >>";} }
                    then send alarm.itm via alarm;
                    then done;
                  }
                  action stop {
                    first start;
                    then send new AadlEvent() via stop_pumping_completely;
                    then done;
                  }
                  first alarm_var then joined;
                  first alarm_out then joined;
                  first stop then joined;
                  join joined;
                  then done;
                }
                then done;
Q [569] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::ph`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d

Alarm_Thread.i: <<M(normal) and x>> A <<M(btty)>> for d: normal-[x]->btty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (defective_btty@now and (exists v~Item that
                                          v in I[[defective_btty::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [960] // BLESS's concurrent composition (&):  a fork of disjoint branches
                first start;
                then accept AadlEvent via defective_btty {
                  @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                    "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
                    "WarningType::No_Warning and defective_btty@now >>";} }
                then action outputs {
                  first start;
                  then fork concurrently;
                    then alarm_var;
                    then alarm_out;
                    then stop;
                  action alarm_var {
                    @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                      "AlarmType::Defective_Battery >>";}
                    first start;
                    then assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery;
                    then done;
                  }
                  action alarm_out {
                    first start;
                    then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery {
                      @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                        "AlarmType::Defective_Battery >>";} }
                    then send alarm.itm via alarm;
                    then done;
                  }
                  action stop {
                    first start;
                    then send new AadlEvent() via stop_pumping_completely;
                    then done;
                  }
                  first alarm_var then joined;
                  first alarm_out then joined;
                  first stop then joined;
                  join joined;
                  then done;
                }
                then done;
Q [572] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::d`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::btlo

Alarm_Thread.i: <<M(normal) and x>> A <<M(btty)>> for btlo: normal-[x]->btty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (low_battery_warning@now and (exists v~Item that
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
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1005] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via low_battery_warning {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::No_Warning and low_battery_warning@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then kvo;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Low_Battery >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Low_Battery;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Low_Battery {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Low_Battery >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action kvo {
                     first start;
                     then send new AadlEvent() via pump_at_KVO_rate;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first kvo then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [572] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::btlo`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::uso

Alarm_Thread.i: <<M(normal) and x>> A <<M(occluded)>> for uso: normal-[x]->occluded{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (upstream_occlusion@now and (exists v~Item that
                                              v in
                                             I[[upstream_occlusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1050] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via upstream_occlusion {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::No_Warning and upstream_occlusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::upstream_occlusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::upstream_occlusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [576] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::uso`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dso

Alarm_Thread.i: <<M(normal) and x>> A <<M(occluded)>> for dso: normal-[x]->occluded{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (downstream_occlusion@now and (exists v~Item that
                                                v in
                                           I[[downstream_occlusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1095] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via downstream_occlusion {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::No_Warning and downstream_occlusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::downstream_occlusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::downstream_occlusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [576] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::dso`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bub

Alarm_Thread.i: <<M(normal) and x>> A <<M(air)>> for bub: normal-[x]->air{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (bubble@now and (exists v~Item that
                                  v in I[[bubble::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1140] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via bubble {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::No_Warning and bubble@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Air_In_Line >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Air_In_Line >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [580] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::bub`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::baso

Alarm_Thread.i: <<M(normal) and x>> A <<M(over_infusing)>> for baso: normal-[x]->over_infusing{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (basal_overinfusion@now and (exists v~Item that
                                              v in
                                             I[[basal_overinfusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1185] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via basal_overinfusion {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::No_Warning and basal_overinfusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then kvo;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::basal_overinfusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::basal_overinfusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::basal_overinfusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::basal_overinfusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action kvo {
                     first start;
                     then send new AadlEvent() via pump_at_KVO_rate;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first kvo then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [583] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::baso`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolo

Alarm_Thread.i: <<M(normal) and x>> A <<M(over_infusing)>> for bolo: normal-[x]->over_infusing{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (bolus_overinfusion@now and (exists v~Item that
                                              v in
                                             I[[bolus_overinfusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1230] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via bolus_overinfusion {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::No_Warning and bolus_overinfusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then kvo;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::bolus_overinfusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::bolus_overinfusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::bolus_overinfusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::bolus_overinfusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action kvo {
                     first start;
                     then send new AadlEvent() via pump_at_KVO_rate;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first kvo then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [583] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::bolo`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbo

Alarm_Thread.i: <<M(normal) and x>> A <<M(over_infusing)>> for sbo: normal-[x]->over_infusing{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (square_bolus_overinfusion@now and (exists v~Item that
                 v in I[[square_bolus_overinfusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1275] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via square_bolus_overinfusion {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::No_Warning and square_bolus_overinfusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then kvo;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::square_bolus_overinfusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::square_bolus_overinfusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::square_bolus_overinfusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::square_bolus_overinfusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action kvo {
                     first start;
                     then send new AadlEvent() via pump_at_KVO_rate;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first kvo then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [583] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::sbo`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::basu

Alarm_Thread.i: <<M(normal) and x>> A <<M(under_infusing)>> for basu: normal-[x]->under_infusing{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (basal_underinfusion@now and (exists v~Item that
                                               v in
                                            I[[basal_underinfusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1320] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via basal_underinfusion {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::No_Warning and basal_underinfusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then warning_var;
                     then warning_out;
                   action warning_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                       "WarningType::basal_underinfusion >>";}
                     first start;
                     then assign currentWarning := iPCA_Types::WarningType::basal_underinfusion;
                     then done;
                   }
                   action warning_out {
                     first start;
                     then assign warning.itm.value := iPCA_Types::WarningType::basal_underinfusion {
                       @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                         "WarningType::basal_underinfusion >>";} }
                     then send warning.itm via warning;
                     then done;
                   }
                   first warning_var then joined;
                   first warning_out then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [588] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::basu`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bolu

Alarm_Thread.i: <<M(normal) and x>> A <<M(under_infusing)>> for bolu: normal-[x]->under_infusing{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (bolus_underinfusion@now and (exists v~Item that
                                               v in
                                            I[[bolus_underinfusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1358] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via bolus_underinfusion {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::No_Warning and bolus_underinfusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then warning_var;
                     then warning_out;
                   action warning_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                       "WarningType::bolus_underinfusion >>";}
                     first start;
                     then assign currentWarning := iPCA_Types::WarningType::bolus_underinfusion;
                     then done;
                   }
                   action warning_out {
                     first start;
                     then assign warning.itm.value := iPCA_Types::WarningType::bolus_underinfusion {
                       @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                         "WarningType::bolus_underinfusion >>";} }
                     then send warning.itm via warning;
                     then done;
                   }
                   first warning_var then joined;
                   first warning_out then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [588] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::bolu`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::sbu

Alarm_Thread.i: <<M(normal) and x>> A <<M(under_infusing)>> for sbu: normal-[x]->under_infusing{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (square_bolus_underinfusion@now and (exists v~Item that
                 v in I[[square_bolus_underinfusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1396] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via square_bolus_underinfusion {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::No_Warning and square_bolus_underinfusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then warning_var;
                     then warning_out;
                   action warning_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                       "WarningType::square_bolus_underinfusion >>";}
                     first start;
                     then assign currentWarning := iPCA_Types::WarningType::square_bolus_underinfusion;
                     then done;
                   }
                   action warning_out {
                     first start;
                     then assign warning.itm.value := iPCA_Types::WarningType::square_bolus_underinfusion {
                       @Assert{k=AssertKind::post; f="<< I[[warning::itm::value,now]] = "+
                         "WarningType::square_bolus_underinfusion >>";} }
                     then send warning.itm via warning;
                     then done;
                   }
                   first warning_var then joined;
                   first warning_out then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [588] << I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::sbu`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph_low

Alarm_Thread.i: <<M(low) and x>> A <<M(pump_hot)>> for ph_low: low-[x]->pump_hot{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [563] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir)
           and (pump_hpt@now and (exists v~Item that
                                    v in I[[pump_hpt::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(low) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1434] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via pump_hpt {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::Low_Reservoir and pump_hpt@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Pump_Overheated >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Pump_Overheated >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [569] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::ph_low`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d_low

Alarm_Thread.i: <<M(low) and x>> A <<M(btty)>> for d_low: low-[x]->btty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [563] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir)
           and (defective_btty@now and (exists v~Item that
                                          v in I[[defective_btty::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(low) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1478] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via defective_btty {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::Low_Reservoir and defective_btty@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Defective_Battery >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Defective_Battery >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [572] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::d_low`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::uso_low

Alarm_Thread.i: <<M(low) and x>> A <<M(occluded)>> for uso_low: low-[x]->occluded{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [563] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir)
           and (upstream_occlusion@now and (exists v~Item that
                                              v in
                                             I[[upstream_occlusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(low) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1522] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via upstream_occlusion {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::Low_Reservoir and upstream_occlusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::upstream_occlusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::upstream_occlusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [576] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::uso_low`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dso_low

Alarm_Thread.i: <<M(low) and x>> A <<M(occluded)>> for dso_low: low-[x]->occluded{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [563] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir)
           and (downstream_occlusion@now and (exists v~Item that
                                                v in
                                           I[[downstream_occlusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(low) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1566] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via downstream_occlusion {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::Low_Reservoir and downstream_occlusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::downstream_occlusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::downstream_occlusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [576] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::dso_low`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bub_low

Alarm_Thread.i: <<M(low) and x>> A <<M(air)>> for bub_low: low-[x]->air{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [563] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir)
           and (bubble@now and (exists v~Item that
                                  v in I[[bubble::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(low) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1610] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via bubble {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::Low_Reservoir and bubble@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Air_In_Line >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Air_In_Line >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [580] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::bub_low`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er_max

Alarm_Thread.i: <<M(max_dose) and x>> A <<M(empty)>> for er_max: max_dose-[x]->empty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [554] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour)
           and (empty_res@now and (exists v~Item that
                                     v in I[[empty_res::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(max_dose) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1654] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via empty_res {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::at_max_drug_per_hour and empty_res@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Empty_Reservoir >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Empty_Reservoir >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [560] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::er_max`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph_max

Alarm_Thread.i: <<M(max_dose) and x>> A <<M(pump_hot)>> for ph_max: max_dose-[x]->pump_hot{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [554] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour)
           and (pump_hpt@now and (exists v~Item that
                                    v in I[[pump_hpt::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(max_dose) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1698] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via pump_hpt {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::at_max_drug_per_hour and pump_hpt@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Pump_Overheated >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Pump_Overheated >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [569] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::ph_max`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d_max

Alarm_Thread.i: <<M(max_dose) and x>> A <<M(btty)>> for d_max: max_dose-[x]->btty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [554] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour)
           and (defective_btty@now and (exists v~Item that
                                          v in I[[defective_btty::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(max_dose) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1742] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via defective_btty {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::at_max_drug_per_hour and defective_btty@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Defective_Battery >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Defective_Battery >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [572] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::d_max`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::uso_max

Alarm_Thread.i: <<M(max_dose) and x>> A <<M(occluded)>> for uso_max: max_dose-[x]->occluded{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [554] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour)
           and (upstream_occlusion@now and (exists v~Item that
                                              v in
                                             I[[upstream_occlusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(max_dose) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1786] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via upstream_occlusion {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::at_max_drug_per_hour and upstream_occlusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::upstream_occlusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::upstream_occlusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [576] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::uso_max`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dso_max

Alarm_Thread.i: <<M(max_dose) and x>> A <<M(occluded)>> for dso_max: max_dose-[x]->occluded{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [554] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour)
           and (downstream_occlusion@now and (exists v~Item that
                                                v in
                                           I[[downstream_occlusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(max_dose) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1830] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via downstream_occlusion {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::at_max_drug_per_hour and downstream_occlusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::downstream_occlusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::downstream_occlusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [576] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::dso_max`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bub_max

Alarm_Thread.i: <<M(max_dose) and x>> A <<M(air)>> for bub_max: max_dose-[x]->air{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [554] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour)
           and (bubble@now and (exists v~Item that
                                  v in I[[bubble::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(max_dose) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1874] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via bubble {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::at_max_drug_per_hour and bubble@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Air_In_Line >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Air_In_Line >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [580] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::bub_max`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er_hard

Alarm_Thread.i: <<M(hard_limit) and x>> A <<M(empty)>> for er_hard: hard_limit-[x]->empty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [557] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated)
           and (empty_res@now and (exists v~Item that
                                     v in I[[empty_res::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(hard_limit) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1918] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via empty_res {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::hard_limit_violated and empty_res@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Empty_Reservoir >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Empty_Reservoir >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [560] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::er_hard`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph_hard

Alarm_Thread.i: <<M(hard_limit) and x>> A <<M(pump_hot)>> for ph_hard: hard_limit-[x]->pump_hot{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [557] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated)
           and (pump_hpt@now and (exists v~Item that
                                    v in I[[pump_hpt::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(hard_limit) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [1962] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via pump_hpt {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::hard_limit_violated and pump_hpt@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Pump_Overheated >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Pump_Overheated >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [569] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::ph_hard`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d_hard

Alarm_Thread.i: <<M(hard_limit) and x>> A <<M(btty)>> for d_hard: hard_limit-[x]->btty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [557] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated)
           and (defective_btty@now and (exists v~Item that
                                          v in I[[defective_btty::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(hard_limit) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2006] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via defective_btty {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::hard_limit_violated and defective_btty@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Defective_Battery >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Defective_Battery >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [572] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::d_hard`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::uso_hard

Alarm_Thread.i: <<M(hard_limit) and x>> A <<M(occluded)>> for uso_hard: hard_limit-[x]->occluded{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [557] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated)
           and (upstream_occlusion@now and (exists v~Item that
                                              v in
                                             I[[upstream_occlusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(hard_limit) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2050] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via upstream_occlusion {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::hard_limit_violated and upstream_occlusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::upstream_occlusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::upstream_occlusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [576] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::uso_hard`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dso_hard

Alarm_Thread.i: <<M(hard_limit) and x>> A <<M(occluded)>> for dso_hard: hard_limit-[x]->occluded{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [557] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated)
           and (downstream_occlusion@now and (exists v~Item that
                                                v in
                                           I[[downstream_occlusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(hard_limit) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2094] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via downstream_occlusion {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::hard_limit_violated and downstream_occlusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::downstream_occlusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::downstream_occlusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [576] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::dso_hard`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bub_hard

Alarm_Thread.i: <<M(hard_limit) and x>> A <<M(air)>> for bub_hard: hard_limit-[x]->air{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [557] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated)
           and (bubble@now and (exists v~Item that
                                  v in I[[bubble::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(hard_limit) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2138] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via bubble {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::hard_limit_violated and bubble@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Air_In_Line >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Air_In_Line >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [580] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::bub_hard`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er_prime

Alarm_Thread.i: <<M(prime_fail) and x>> A <<M(empty)>> for er_prime: prime_fail-[x]->empty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [566] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure)
           and (empty_res@now and (exists v~Item that
                                     v in I[[empty_res::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(prime_fail) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2182] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via empty_res {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::Priming_Failure and empty_res@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Empty_Reservoir >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Empty_Reservoir >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [560] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::er_prime`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph_prime

Alarm_Thread.i: <<M(prime_fail) and x>> A <<M(pump_hot)>> for ph_prime: prime_fail-[x]->pump_hot{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [566] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure)
           and (pump_hpt@now and (exists v~Item that
                                    v in I[[pump_hpt::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(prime_fail) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2226] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via pump_hpt {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::Priming_Failure and pump_hpt@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Pump_Overheated >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Pump_Overheated >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [569] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::ph_prime`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d_prime

Alarm_Thread.i: <<M(prime_fail) and x>> A <<M(btty)>> for d_prime: prime_fail-[x]->btty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [566] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure)
           and (defective_btty@now and (exists v~Item that
                                          v in I[[defective_btty::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(prime_fail) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2270] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via defective_btty {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::Priming_Failure and defective_btty@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Defective_Battery >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Defective_Battery >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [572] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::d_prime`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::uso_prime

Alarm_Thread.i: <<M(prime_fail) and x>> A <<M(occluded)>> for uso_prime: prime_fail-[x]->occluded{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [566] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure)
           and (upstream_occlusion@now and (exists v~Item that
                                              v in
                                             I[[upstream_occlusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(prime_fail) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2314] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via upstream_occlusion {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::Priming_Failure and upstream_occlusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::upstream_occlusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::upstream_occlusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [576] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::uso_prime`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dso_prime

Alarm_Thread.i: <<M(prime_fail) and x>> A <<M(occluded)>> for dso_prime: prime_fail-[x]->occluded{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [566] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure)
           and (downstream_occlusion@now and (exists v~Item that
                                                v in
                                           I[[downstream_occlusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(prime_fail) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2358] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via downstream_occlusion {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::Priming_Failure and downstream_occlusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::downstream_occlusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::downstream_occlusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [576] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::dso_prime`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bub_prime

Alarm_Thread.i: <<M(prime_fail) and x>> A <<M(air)>> for bub_prime: prime_fail-[x]->air{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [566] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure)
           and (bubble@now and (exists v~Item that
                                  v in I[[bubble::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(prime_fail) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2402] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via bubble {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::Priming_Failure and bubble@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Air_In_Line >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Air_In_Line >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [580] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::bub_prime`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er_btty

Alarm_Thread.i: <<M(btty) and x>> A <<M(empty)>> for er_btty: btty-[x]->empty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [572] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
           and (empty_res@now and (exists v~Item that
                                     v in I[[empty_res::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(btty) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2446] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via empty_res {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::Defective_Battery or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::Low_Battery) and empty_res@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Empty_Reservoir >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Empty_Reservoir >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [560] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::er_btty`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph_btty

Alarm_Thread.i: <<M(btty) and x>> A <<M(pump_hot)>> for ph_btty: btty-[x]->pump_hot{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [572] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
           and (pump_hpt@now and (exists v~Item that
                                    v in I[[pump_hpt::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(btty) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2491] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via pump_hpt {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::Defective_Battery or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::Low_Battery) and pump_hpt@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Pump_Overheated >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Pump_Overheated >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [569] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::ph_btty`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d_btty

Alarm_Thread.i: <<M(btty) and x>> A <<M(btty)>> for d_btty: btty-[x]->btty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [572] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
           and (defective_btty@now and (exists v~Item that
                                          v in I[[defective_btty::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(btty) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2536] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via defective_btty {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::Defective_Battery or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::Low_Battery) and defective_btty@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Defective_Battery >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Defective_Battery >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [572] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::d_btty`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::uso_btty

Alarm_Thread.i: <<M(btty) and x>> A <<M(occluded)>> for uso_btty: btty-[x]->occluded{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [572] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
           and (upstream_occlusion@now and (exists v~Item that
                                              v in
                                             I[[upstream_occlusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(btty) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2581] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via upstream_occlusion {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::Defective_Battery or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::Low_Battery) and upstream_occlusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::upstream_occlusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::upstream_occlusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [576] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::uso_btty`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dso_btty

Alarm_Thread.i: <<M(btty) and x>> A <<M(occluded)>> for dso_btty: btty-[x]->occluded{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [572] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
           and (downstream_occlusion@now and (exists v~Item that
                                                v in
                                           I[[downstream_occlusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(btty) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2626] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via downstream_occlusion {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::Defective_Battery or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::Low_Battery) and downstream_occlusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::downstream_occlusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::downstream_occlusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [576] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::dso_btty`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bub_btty

Alarm_Thread.i: <<M(btty) and x>> A <<M(air)>> for bub_btty: btty-[x]->air{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [572] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
           and (bubble@now and (exists v~Item that
                                  v in I[[bubble::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(btty) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2671] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via bubble {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::Defective_Battery or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::Low_Battery) and bubble@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Air_In_Line >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Air_In_Line >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [580] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::bub_btty`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er_over

Alarm_Thread.i: <<M(over_infusing) and x>> A <<M(empty)>> for er_over: over_infusing-[x]->empty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [583] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion)
           and (empty_res@now and (exists v~Item that
                                     v in I[[empty_res::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(over_infusing) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2716] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via empty_res {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::basal_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::bolus_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::square_bolus_overinfusion) and empty_res@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Empty_Reservoir >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Empty_Reservoir >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [560] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::er_over`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph_over

Alarm_Thread.i: <<M(over_infusing) and x>> A <<M(pump_hot)>> for ph_over: over_infusing-[x]->pump_hot{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [583] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion)
           and (pump_hpt@now and (exists v~Item that
                                    v in I[[pump_hpt::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(over_infusing) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2762] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via pump_hpt {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::basal_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::bolus_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::square_bolus_overinfusion) and pump_hpt@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Pump_Overheated >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Pump_Overheated >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [569] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::ph_over`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d_over

Alarm_Thread.i: <<M(over_infusing) and x>> A <<M(btty)>> for d_over: over_infusing-[x]->btty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [583] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion)
           and (defective_btty@now and (exists v~Item that
                                          v in I[[defective_btty::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(over_infusing) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2808] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via defective_btty {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::basal_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::bolus_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::square_bolus_overinfusion) and defective_btty@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Defective_Battery >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Defective_Battery >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [572] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::d_over`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::uso_over

Alarm_Thread.i: <<M(over_infusing) and x>> A <<M(occluded)>> for uso_over: over_infusing-[x]->occluded{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [583] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion)
           and (upstream_occlusion@now and (exists v~Item that
                                              v in
                                             I[[upstream_occlusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(over_infusing) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2854] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via upstream_occlusion {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::basal_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::bolus_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::square_bolus_overinfusion) and upstream_occlusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::upstream_occlusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::upstream_occlusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [576] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::uso_over`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dso_over

Alarm_Thread.i: <<M(over_infusing) and x>> A <<M(occluded)>> for dso_over: over_infusing-[x]->occluded{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [583] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion)
           and (downstream_occlusion@now and (exists v~Item that
                                                v in
                                           I[[downstream_occlusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(over_infusing) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2900] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via downstream_occlusion {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::basal_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::bolus_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::square_bolus_overinfusion) and downstream_occlusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::downstream_occlusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::downstream_occlusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [576] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::dso_over`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bub_over

Alarm_Thread.i: <<M(over_infusing) and x>> A <<M(air)>> for bub_over: over_infusing-[x]->air{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [583] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion)
           and (bubble@now and (exists v~Item that
                                  v in I[[bubble::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(over_infusing) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2946] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via bubble {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::basal_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::bolus_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::square_bolus_overinfusion) and bubble@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Air_In_Line >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Air_In_Line >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [580] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::bub_over`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er_under

Alarm_Thread.i: <<M(under_infusing) and x>> A <<M(empty)>> for er_under: under_infusing-[x]->empty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [588] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion)
           and (empty_res@now and (exists v~Item that
                                     v in I[[empty_res::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(under_infusing) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [2992] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via empty_res {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::basal_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::bolus_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::square_bolus_underinfusion) and empty_res@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Empty_Reservoir >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Empty_Reservoir >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [560] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::er_under`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph_under

Alarm_Thread.i: <<M(under_infusing) and x>> A <<M(pump_hot)>> for ph_under: under_infusing-[x]->pump_hot{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [588] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion)
           and (pump_hpt@now and (exists v~Item that
                                    v in I[[pump_hpt::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(under_infusing) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [3038] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via pump_hpt {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::basal_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::bolus_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::square_bolus_underinfusion) and pump_hpt@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Pump_Overheated >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Pump_Overheated;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Pump_Overheated >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [569] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::ph_under`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d_under

Alarm_Thread.i: <<M(under_infusing) and x>> A <<M(btty)>> for d_under: under_infusing-[x]->btty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [588] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion)
           and (defective_btty@now and (exists v~Item that
                                          v in I[[defective_btty::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(under_infusing) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [3084] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via defective_btty {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::basal_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::bolus_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::square_bolus_underinfusion) and defective_btty@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Defective_Battery >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Defective_Battery;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Defective_Battery >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [572] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::d_under`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::uso_under

Alarm_Thread.i: <<M(under_infusing) and x>> A <<M(occluded)>> for uso_under: under_infusing-[x]->occluded{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [588] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion)
           and (upstream_occlusion@now and (exists v~Item that
                                              v in
                                             I[[upstream_occlusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(under_infusing) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [3130] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via upstream_occlusion {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::basal_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::bolus_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::square_bolus_underinfusion) and upstream_occlusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::upstream_occlusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::upstream_occlusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::upstream_occlusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::upstream_occlusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [576] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::uso_under`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::dso_under

Alarm_Thread.i: <<M(under_infusing) and x>> A <<M(occluded)>> for dso_under: under_infusing-[x]->occluded{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [588] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion)
           and (downstream_occlusion@now and (exists v~Item that
                                                v in
                                           I[[downstream_occlusion::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(under_infusing) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [3176] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via downstream_occlusion {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::basal_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::bolus_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::square_bolus_underinfusion) and downstream_occlusion@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::downstream_occlusion >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::downstream_occlusion;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::downstream_occlusion {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::downstream_occlusion >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [576] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::dso_under`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::bub_under

Alarm_Thread.i: <<M(under_infusing) and x>> A <<M(air)>> for bub_under: under_infusing-[x]->air{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [588] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion)
           and (bubble@now and (exists v~Item that
                                  v in I[[bubble::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(under_infusing) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [3222] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via bubble {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::basal_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::bolus_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::square_bolus_underinfusion) and bubble@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then alarm_var;
                     then alarm_out;
                     then stop;
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::Air_In_Line >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::Air_In_Line;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::Air_In_Line {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::Air_In_Line >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   action stop {
                     first start;
                     then send new AadlEvent() via stop_pumping_completely;
                     then done;
                   }
                   first alarm_var then joined;
                   first alarm_out then joined;
                   first stop then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [580] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::bub_under`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_max_dose

Alarm_Thread.i: <<M(max_dose) and x>> A <<M(normal)>> for reset_max_dose: max_dose-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [554] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(max_dose) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [3268] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via cp_reset_alarm {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::at_max_drug_per_hour and cp_reset_alarm@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then warning_var;
                     then warning_out;
                     then alarm_var;
                     then alarm_out;
                   action warning_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                       "WarningType::No_Warning >>";}
                     first start;
                     then assign currentWarning := iPCA_Types::WarningType::No_Warning;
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
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::No_Alarm >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::No_Alarm >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   first warning_var then joined;
                   first warning_out then joined;
                   first alarm_var then joined;
                   first alarm_out then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [550] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::reset_max_dose`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_hard_limit

Alarm_Thread.i: <<M(hard_limit) and x>> A <<M(normal)>> for reset_hard_limit: hard_limit-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [557] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(hard_limit) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [3324] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via cp_reset_alarm {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::hard_limit_violated and cp_reset_alarm@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then warning_var;
                     then warning_out;
                     then alarm_var;
                     then alarm_out;
                   action warning_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                       "WarningType::No_Warning >>";}
                     first start;
                     then assign currentWarning := iPCA_Types::WarningType::No_Warning;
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
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::No_Alarm >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::No_Alarm >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   first warning_var then joined;
                   first warning_out then joined;
                   first alarm_var then joined;
                   first alarm_out then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [550] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::reset_hard_limit`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_empty

Alarm_Thread.i: <<M(empty) and x>> A <<M(normal)>> for reset_empty: empty-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [560] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(empty) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [3380] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via cp_reset_alarm {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::Empty_Reservoir and cp_reset_alarm@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then warning_var;
                     then warning_out;
                     then alarm_var;
                     then alarm_out;
                   action warning_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                       "WarningType::No_Warning >>";}
                     first start;
                     then assign currentWarning := iPCA_Types::WarningType::No_Warning;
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
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::No_Alarm >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::No_Alarm >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   first warning_var then joined;
                   first warning_out then joined;
                   first alarm_var then joined;
                   first alarm_out then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [550] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::reset_empty`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_low

Alarm_Thread.i: <<M(low) and x>> A <<M(normal)>> for reset_low: low-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [563] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(low) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [3436] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via cp_reset_alarm {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::Low_Reservoir and cp_reset_alarm@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then warning_var;
                     then warning_out;
                     then alarm_var;
                     then alarm_out;
                   action warning_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                       "WarningType::No_Warning >>";}
                     first start;
                     then assign currentWarning := iPCA_Types::WarningType::No_Warning;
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
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::No_Alarm >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::No_Alarm >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   first warning_var then joined;
                   first warning_out then joined;
                   first alarm_var then joined;
                   first alarm_out then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [550] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::reset_low`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_prime_fail

Alarm_Thread.i: <<M(prime_fail) and x>> A <<M(normal)>> for reset_prime_fail: prime_fail-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [566] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(prime_fail) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [3492] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via cp_reset_alarm {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::Priming_Failure and cp_reset_alarm@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then warning_var;
                     then warning_out;
                     then alarm_var;
                     then alarm_out;
                   action warning_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                       "WarningType::No_Warning >>";}
                     first start;
                     then assign currentWarning := iPCA_Types::WarningType::No_Warning;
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
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::No_Alarm >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::No_Alarm >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   first warning_var then joined;
                   first warning_out then joined;
                   first alarm_var then joined;
                   first alarm_out then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [550] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::reset_prime_fail`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_pump_hot

Alarm_Thread.i: <<M(pump_hot) and x>> A <<M(normal)>> for reset_pump_hot: pump_hot-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [569] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(pump_hot) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [3548] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via cp_reset_alarm {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::Pump_Overheated and cp_reset_alarm@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then warning_var;
                     then warning_out;
                     then alarm_var;
                     then alarm_out;
                   action warning_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                       "WarningType::No_Warning >>";}
                     first start;
                     then assign currentWarning := iPCA_Types::WarningType::No_Warning;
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
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::No_Alarm >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::No_Alarm >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   first warning_var then joined;
                   first warning_out then joined;
                   first alarm_var then joined;
                   first alarm_out then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [550] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::reset_pump_hot`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_btty

Alarm_Thread.i: <<M(btty) and x>> A <<M(normal)>> for reset_btty: btty-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [572] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(btty) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [3604] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via cp_reset_alarm {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::Defective_Battery or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::Low_Battery) and cp_reset_alarm@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then warning_var;
                     then warning_out;
                     then alarm_var;
                     then alarm_out;
                   action warning_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                       "WarningType::No_Warning >>";}
                     first start;
                     then assign currentWarning := iPCA_Types::WarningType::No_Warning;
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
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::No_Alarm >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::No_Alarm >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   first warning_var then joined;
                   first warning_out then joined;
                   first alarm_var then joined;
                   first alarm_out then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [550] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::reset_btty`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_occluded

Alarm_Thread.i: <<M(occluded) and x>> A <<M(normal)>> for reset_occluded: occluded-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [576] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::upstream_occlusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::downstream_occlusion)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(occluded) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [3661] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via cp_reset_alarm {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::upstream_occlusion or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::downstream_occlusion) and cp_reset_alarm@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then warning_var;
                     then warning_out;
                     then alarm_var;
                     then alarm_out;
                   action warning_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                       "WarningType::No_Warning >>";}
                     first start;
                     then assign currentWarning := iPCA_Types::WarningType::No_Warning;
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
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::No_Alarm >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::No_Alarm >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   first warning_var then joined;
                   first warning_out then joined;
                   first alarm_var then joined;
                   first alarm_out then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [550] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::reset_occluded`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_air

Alarm_Thread.i: <<M(air) and x>> A <<M(normal)>> for reset_air: air-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [580] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Air_In_Line)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(air) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [3718] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via cp_reset_alarm {
                   @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::Air_In_Line and cp_reset_alarm@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then warning_var;
                     then warning_out;
                     then alarm_var;
                     then alarm_out;
                   action warning_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                       "WarningType::No_Warning >>";}
                     first start;
                     then assign currentWarning := iPCA_Types::WarningType::No_Warning;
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
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::No_Alarm >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::No_Alarm >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   first warning_var then joined;
                   first warning_out then joined;
                   first alarm_var then joined;
                   first alarm_out then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [550] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::reset_air`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_over_infusing

Alarm_Thread.i: <<M(over_infusing) and x>> A <<M(normal)>> for reset_over_infusing: over_infusing-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [583] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::basal_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::bolus_overinfusion
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::square_bolus_overinfusion)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(over_infusing) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [3774] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via cp_reset_alarm {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::basal_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::bolus_overinfusion or I[[Alarm_Thread::currentAlarm,now]] = "+
                     "AlarmType::square_bolus_overinfusion) and cp_reset_alarm@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then warning_var;
                     then warning_out;
                     then alarm_var;
                     then alarm_out;
                   action warning_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                       "WarningType::No_Warning >>";}
                     first start;
                     then assign currentWarning := iPCA_Types::WarningType::No_Warning;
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
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::No_Alarm >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::No_Alarm >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   first warning_var then joined;
                   first warning_out then joined;
                   first alarm_var then joined;
                   first alarm_out then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [550] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::reset_over_infusing`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_under_infusing

Alarm_Thread.i: <<M(under_infusing) and x>> A <<M(normal)>> for reset_under_infusing: under_infusing-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [588] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::basal_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::bolus_underinfusion
               or I[[Alarm_Thread::currentWarning,now]] = WarningType::square_bolus_underinfusion)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(under_infusing) ., now are
                  not ((empty_res@u and (exists v~Item that
                                           v in I[[empty_res::incomingBuffer::elements,u]]))
                                               or (pump_hpt@u and (exists v~Item that
                                                     v in
                                                         I[[pump_hpt::incomingBuffer::elements,u]]))
                                                         or
                                                         (defective_btty@u and (exists v~Item that
                                                               v in
                                                   I[[defective_btty::incomingBuffer::elements,u]]))
                                                                   or
                                                                   (upstream_occlusion@u
                                                                   and (exists v~Item that
                                                                         v in
                                               I[[upstream_occlusion::incomingBuffer::elements,u]]))
                                                                             or
                                                                             (downstream_occlusion@u
                                                                             and (exists v~Item that
                                                                                   v in
                                             I[[downstream_occlusion::incomingBuffer::elements,u]]))
                                                                                       or
                                                                                       (bubble@u
                                                                                       and
                                                                                       (exists
                                                                                       v~Item that
                                                                                             v in
                                                           I[[bubble::incomingBuffer::elements,u]]))
                                                                                                 or
                                                                                   (cp_reset_alarm@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                 I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [3832] // BLESS's concurrent composition (&):  a fork of disjoint branches
                 first start;
                 then accept AadlEvent via cp_reset_alarm {
                   @Assert{k=AssertKind::post; f="<< (I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::basal_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::bolus_underinfusion or I[[Alarm_Thread::currentWarning,now]] = "+
                     "WarningType::square_bolus_underinfusion) and cp_reset_alarm@now >>";} }
                 then action outputs {
                   first start;
                   then fork concurrently;
                     then warning_var;
                     then warning_out;
                     then alarm_var;
                     then alarm_out;
                   action warning_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentWarning,now]] = "+
                       "WarningType::No_Warning >>";}
                     first start;
                     then assign currentWarning := iPCA_Types::WarningType::No_Warning;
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
                   action alarm_var {
                     @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
                       "AlarmType::No_Alarm >>";}
                     first start;
                     then assign currentAlarm := iPCA_Types::AlarmType::No_Alarm;
                     then done;
                   }
                   action alarm_out {
                     first start;
                     then assign alarm.itm.value := iPCA_Types::AlarmType::No_Alarm {
                       @Assert{k=AssertKind::post; f="<< I[[alarm::itm::value,now]] = "+
                         "AlarmType::No_Alarm >>";} }
                     then send alarm.itm via alarm;
                     then done;
                   }
                   first warning_var then joined;
                   first warning_out then joined;
                   first alarm_var then joined;
                   first alarm_out then joined;
                   join joined;
                   then done;
                 }
                 then done;
Q [550] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::reset_under_infusing`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::quit_normal

Alarm_Thread.i: <<M(normal) and x>> A <<M(done_)>> for quit_normal: normal-[x]->done_{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [550] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
           and (quit@now and (exists v~Item that
                                v in I[[quit::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(normal) ., now are
                  not ((max_dose_warning@u and (exists v~Item that
                                                  v in
                                                 I[[max_dose_warning::incomingBuffer::elements,u]]))
                                                      or (bolus_withheld@u and (exists v~Item that
                                                            v in
                                                   I[[bolus_withheld::incomingBuffer::elements,u]]))
                                                                or
                                                                (cp_reset_alarm@u
                                                                and (exists v~Item that
                                                                      v in
                                                   I[[cp_reset_alarm::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (hard_limit_violation@u
                                                                          and (exists v~Item that
                                                                                v in
                                             I[[hard_limit_violation::incomingBuffer::elements,u]]))
                                                                                    or
                                                                                    (empty_res@u
                                                                                    and
                                                                                    (exists v~Item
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
                                                                                             (quit@u
                                                                                                 and
                                                                                             (exists
                                                                                              v~Item
                                                                                                that
                                                                                                   v in
                                                           I[[quit::incomingBuffer::elements,u]]))))
                                                                                                  >>
S [3891] first start;
         then accept AadlEvent via quit {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
             "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
             "WarningType::No_Warning and quit@now >>";} }
         then done;
Q [592] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::quit_normal`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end AT_0.Alarm_Thread.i
