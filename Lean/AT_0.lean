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
P [514] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and I[[iPCA_Assertions::NO_ALARM,now]] = true
               and I[[iPCA_Assertions::NO_WARNING,now]] = true >>
S [550] // BLESS's concurrent composition (&):  a fork of disjoint branches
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
Q [519] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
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
S [581] // BLESS's concurrent composition (&):  a fork of disjoint branches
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
Q [523] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::md`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::hlv

Alarm_Thread.i: <<M(normal) and x>> A <<M(hard_limit)>> for hlv: normal-[x]->hard_limit{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [626] // BLESS's concurrent composition (&):  a fork of disjoint branches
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
Q [526] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::hlv`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::er

Alarm_Thread.i: <<M(normal) and x>> A <<M(empty)>> for er: normal-[x]->empty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [664] // BLESS's concurrent composition (&):  a fork of disjoint branches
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
Q [529] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::er`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::lr

Alarm_Thread.i: <<M(normal) and x>> A <<M(low)>> for lr: normal-[x]->low{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [709] // BLESS's concurrent composition (&):  a fork of disjoint branches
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
Q [532] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::lr`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::pf

Alarm_Thread.i: <<M(normal) and x>> A <<M(prime_fail)>> for pf: normal-[x]->prime_fail{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [747] // BLESS's concurrent composition (&):  a fork of disjoint branches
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
Q [535] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::pf`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::ph

Alarm_Thread.i: <<M(normal) and x>> A <<M(pump_hot)>> for ph: normal-[x]->pump_hot{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [785] // BLESS's concurrent composition (&):  a fork of disjoint branches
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
Q [538] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::ph`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::d

Alarm_Thread.i: <<M(normal) and x>> A <<M(btty)>> for d: normal-[x]->btty{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [830] // BLESS's concurrent composition (&):  a fork of disjoint branches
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
Q [541] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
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
S [875] // BLESS's concurrent composition (&):  a fork of disjoint branches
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
Q [541] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::btlo`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::reset_max_dose

Alarm_Thread.i: <<M(max_dose) and x>> A <<M(normal)>> for reset_max_dose: max_dose-[x]->normal{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [523] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(max_dose) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [920] // BLESS's concurrent composition (&):  a fork of disjoint branches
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
Q [519] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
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
P [526] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(hard_limit) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [976] // BLESS's concurrent composition (&):  a fork of disjoint branches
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
Q [519] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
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
P [529] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(empty) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [1032] // BLESS's concurrent composition (&):  a fork of disjoint branches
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
Q [519] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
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
P [532] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(low) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [1088] // BLESS's concurrent composition (&):  a fork of disjoint branches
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
Q [519] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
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
P [535] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(prime_fail) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [1144] // BLESS's concurrent composition (&):  a fork of disjoint branches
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
Q [519] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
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
P [538] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(pump_hot) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [1200] // BLESS's concurrent composition (&):  a fork of disjoint branches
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
Q [519] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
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
P [541] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(btty) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [1256] // BLESS's concurrent composition (&):  a fork of disjoint branches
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
Q [519] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::reset_btty`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Thread.i::quit_normal

Alarm_Thread.i: <<M(normal) and x>> A <<M(done_)>> for quit_normal: normal-[x]->done_{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1314] first start;
         then accept AadlEvent via quit {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Thread::currentAlarm,now]] = "+
             "AlarmType::No_Alarm and I[[Alarm_Thread::currentWarning,now]] = "+
             "WarningType::No_Warning and quit@now >>";} }
         then done;
Q [544] << true >>
```

Reduced in `AT_1` (its obligations derived from `Alarm_Thread.i::quit_normal`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `AT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end AT_0.Alarm_Thread.i
