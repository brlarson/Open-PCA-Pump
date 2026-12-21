import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# AT_2:  AT_1.po with atomic actions reduced

Generated from `AT_2.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace AT_2.Alarm_Thread.i

/-- Alarm_Thread.i: <<P>> -> <<Q[alarm.itm.value := iPCA_Types::AlarmType::No_Alarm]>> for assignment (Assignment, wp) in go.1.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::go.1.1
By: Assignment
P [514] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and I[[iPCA_Assertions::NO_ALARM,now]] = true
               and I[[iPCA_Assertions::NO_WARNING,now]] = true >>
S [557] ->
Q [558] << (AlarmType::No_Alarm) = AlarmType::No_Alarm >>
``` -/
theorem «go.1.1.1» :
    holds (cond% << go_1_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)
    implies
    ((AlarmType::No_Alarm) = AlarmType::No_Alarm)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[warning.itm.value := iPCA_Types::WarningType::No_Warning]>> for assignment (Assignment, wp) in go.2.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::go.2.1
By: Assignment
P [514] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and I[[iPCA_Assertions::NO_ALARM,now]] = true
               and I[[iPCA_Assertions::NO_WARNING,now]] = true >>
S [565] ->
Q [566] << (WarningType::No_Warning) = WarningType::No_Warning >>
``` -/
theorem «go.2.1.1» :
    holds (cond% << go_2_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and I[[iPCA_Assertions::NO_ALARM,now]] = true
      and I[[iPCA_Assertions::NO_WARNING,now]] = true)
    implies
    ((WarningType::No_Warning) = WarningType::No_Warning)) >>) := by
  po_tauto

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

/-- Alarm_Thread.i: <<P>> -> <<Q>> for input on port max_dose_warning (Accept) in md.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::md.1
By: Accept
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
S [583] ->
Q [584] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and max_dose_warning@now >>
``` -/
theorem «md.1.1» :
    holds (cond% << md_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion,quit,normal~Occurrence :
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
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
      and (max_dose_warning@now and (exists v~Item that v in I[[max_dose_warning::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(normal) ., now are not ((max_dose_warning@u
      and (exists v~Item that v in I[[max_dose_warning::incomingBuffer::elements,u]]))
      or (hard_limit_violation@u and (exists v~Item that v in I[[hard_limit_violation::incomingBuffer::elements,u]]))
      or (empty_res@u and (exists v~Item that v in I[[empty_res::incomingBuffer::elements,u]]))
      or (low_res@u and (exists v~Item that v in I[[low_res::incomingBuffer::elements,u]]))
      or (priming_failure@u and (exists v~Item that v in I[[priming_failure::incomingBuffer::elements,u]]))
      or (pump_hpt@u and (exists v~Item that v in I[[pump_hpt::incomingBuffer::elements,u]]))
      or (defective_btty@u and (exists v~Item that v in I[[defective_btty::incomingBuffer::elements,u]]))
      or (low_battery_warning@u and (exists v~Item that v in I[[low_battery_warning::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and max_dose_warning@now)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentWarning := iPCA_Types::WarningType::at_max_drug_per_hour]>> for assignment (Assignment, wp) in md.2.1.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::md.2.1.1
By: Assignment
P [584] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and max_dose_warning@now >>
S [597] ->
Q [594] << (WarningType::at_max_drug_per_hour) = WarningType::at_max_drug_per_hour >>
``` -/
theorem «md.2.1.1.1» :
    holds (cond% << md_2_1_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and max_dose_warning@now)
    implies
    ((WarningType::at_max_drug_per_hour) = WarningType::at_max_drug_per_hour)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[warning.itm.value := iPCA_Types::WarningType::at_max_drug_per_hour]>> for assignment (Assignment, wp) in md.2.2.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::md.2.2.1
By: Assignment
P [584] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and max_dose_warning@now >>
S [602] ->
Q [603] << (WarningType::at_max_drug_per_hour) = WarningType::at_max_drug_per_hour >>
``` -/
theorem «md.2.2.1.1» :
    holds (cond% << md_2_2_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and max_dose_warning@now)
    implies
    ((WarningType::at_max_drug_per_hour) = WarningType::at_max_drug_per_hour)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<M(pump_at_KVO_rate)>> for output on event port pump_at_KVO_rate (SendEventPort) in md.2.3.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::md.2.3.1
By: SendEventPort
P [584] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and max_dose_warning@now >>
S [610] ->
Q [377] << PUMP_KVO() >>
``` -/
theorem «md.2.3.1.1» :
    holds (cond% << md_2_3_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and max_dose_warning@now)
    implies
    ((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true or I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true
      or I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true or I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true
      or (realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) < realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the maximum dose infused (max_dose_warning's assumption), a disjunct of PUMP_KVO()
  exact Or.inr (Or.inr (Or.inr (Or.inl (hA.1 hP.2.2))))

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

/-- Alarm_Thread.i: <<P>> -> <<Q>> for input on port hard_limit_violation (Accept) in hlv.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::hlv.1
By: Accept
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
S [628] ->
Q [629] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and hard_limit_violation@now >>
``` -/
theorem «hlv.1.1» :
    holds (cond% << hlv_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion,quit,normal~Occurrence :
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
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
      and (hard_limit_violation@now and (exists v~Item that v in
      I[[hard_limit_violation::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(normal) ., now are not ((max_dose_warning@u
      and (exists v~Item that v in I[[max_dose_warning::incomingBuffer::elements,u]]))
      or (hard_limit_violation@u and (exists v~Item that v in I[[hard_limit_violation::incomingBuffer::elements,u]]))
      or (empty_res@u and (exists v~Item that v in I[[empty_res::incomingBuffer::elements,u]]))
      or (low_res@u and (exists v~Item that v in I[[low_res::incomingBuffer::elements,u]]))
      or (priming_failure@u and (exists v~Item that v in I[[priming_failure::incomingBuffer::elements,u]]))
      or (pump_hpt@u and (exists v~Item that v in I[[pump_hpt::incomingBuffer::elements,u]]))
      or (defective_btty@u and (exists v~Item that v in I[[defective_btty::incomingBuffer::elements,u]]))
      or (low_battery_warning@u and (exists v~Item that v in I[[low_battery_warning::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and hard_limit_violation@now)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentWarning := iPCA_Types::WarningType::hard_limit_violated]>> for assignment (Assignment, wp) in hlv.2.1.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::hlv.2.1.1
By: Assignment
P [629] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and hard_limit_violation@now >>
S [641] ->
Q [638] << (WarningType::hard_limit_violated) = WarningType::hard_limit_violated >>
``` -/
theorem «hlv.2.1.1.1» :
    holds (cond% << hlv_2_1_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and hard_limit_violation@now)
    implies
    ((WarningType::hard_limit_violated) = WarningType::hard_limit_violated)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[warning.itm.value := iPCA_Types::WarningType::hard_limit_violated]>> for assignment (Assignment, wp) in hlv.2.2.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::hlv.2.2.1
By: Assignment
P [629] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and hard_limit_violation@now >>
S [646] ->
Q [647] << (WarningType::hard_limit_violated) = WarningType::hard_limit_violated >>
``` -/
theorem «hlv.2.2.1.1» :
    holds (cond% << hlv_2_2_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and hard_limit_violation@now)
    implies
    ((WarningType::hard_limit_violated) = WarningType::hard_limit_violated)) >>) := by
  po_tauto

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

/-- Alarm_Thread.i: <<P>> -> <<Q>> for input on port empty_res (Accept) in er.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::er.1
By: Accept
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
S [666] ->
Q [667] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and empty_res@now >>
``` -/
theorem «er.1.1» :
    holds (cond% << er_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion,quit,normal~Occurrence :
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
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
      and (empty_res@now and (exists v~Item that v in I[[empty_res::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(normal) ., now are not ((max_dose_warning@u
      and (exists v~Item that v in I[[max_dose_warning::incomingBuffer::elements,u]]))
      or (hard_limit_violation@u and (exists v~Item that v in I[[hard_limit_violation::incomingBuffer::elements,u]]))
      or (empty_res@u and (exists v~Item that v in I[[empty_res::incomingBuffer::elements,u]]))
      or (low_res@u and (exists v~Item that v in I[[low_res::incomingBuffer::elements,u]]))
      or (priming_failure@u and (exists v~Item that v in I[[priming_failure::incomingBuffer::elements,u]]))
      or (pump_hpt@u and (exists v~Item that v in I[[pump_hpt::incomingBuffer::elements,u]]))
      or (defective_btty@u and (exists v~Item that v in I[[defective_btty::incomingBuffer::elements,u]]))
      or (low_battery_warning@u and (exists v~Item that v in I[[low_battery_warning::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and empty_res@now)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentAlarm := iPCA_Types::AlarmType::Empty_Reservoir]>> for assignment (Assignment, wp) in er.2.1.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::er.2.1.1
By: Assignment
P [667] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and empty_res@now >>
S [680] ->
Q [677] << (AlarmType::Empty_Reservoir) = AlarmType::Empty_Reservoir >>
``` -/
theorem «er.2.1.1.1» :
    holds (cond% << er_2_1_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and empty_res@now)
    implies
    ((AlarmType::Empty_Reservoir) = AlarmType::Empty_Reservoir)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[alarm.itm.value := iPCA_Types::AlarmType::Empty_Reservoir]>> for assignment (Assignment, wp) in er.2.2.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::er.2.2.1
By: Assignment
P [667] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and empty_res@now >>
S [685] ->
Q [686] << (AlarmType::Empty_Reservoir) = AlarmType::Empty_Reservoir >>
``` -/
theorem «er.2.2.1.1» :
    holds (cond% << er_2_2_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and empty_res@now)
    implies
    ((AlarmType::Empty_Reservoir) = AlarmType::Empty_Reservoir)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<M(stop_pumping_completely)>> for output on event port stop_pumping_completely (SendEventPort) in er.2.3.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::er.2.3.1
By: SendEventPort
P [667] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and empty_res@now >>
S [693] ->
Q [372] << STOP_PUMP() >>
``` -/
theorem «er.2.3.1.1» :
    holds (cond% << er_2_3_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and empty_res@now)
    implies
    ((I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true or (realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]])) or I[[iPCA_Assertions::TM_FAIL,now]] = true
      or I[[iPCA_Assertions::RAM_FAIL,now]] = true or I[[iPCA_Assertions::ROM_FAIL,now]] = true
      or I[[iPCA_Assertions::CPU_FAIL,now]] = true or I[[iPCA_Assertions::AIR_IN_LINE,now]] = true
      or I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true or I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true
      or I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- an empty reservoir (empty_res's assumption), the last of STOP_PUMP()'s ten disjuncts
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hA.2.2.1 hP.2.2)))))))))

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

/-- Alarm_Thread.i: <<P>> -> <<Q>> for input on port low_res (Accept) in lr.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::lr.1
By: Accept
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
S [711] ->
Q [712] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and low_res@now >>
``` -/
theorem «lr.1.1» :
    holds (cond% << lr_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion,quit,normal~Occurrence :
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
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
      and (low_res@now and (exists v~Item that v in I[[low_res::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(normal) ., now are not ((max_dose_warning@u
      and (exists v~Item that v in I[[max_dose_warning::incomingBuffer::elements,u]]))
      or (hard_limit_violation@u and (exists v~Item that v in I[[hard_limit_violation::incomingBuffer::elements,u]]))
      or (empty_res@u and (exists v~Item that v in I[[empty_res::incomingBuffer::elements,u]]))
      or (low_res@u and (exists v~Item that v in I[[low_res::incomingBuffer::elements,u]]))
      or (priming_failure@u and (exists v~Item that v in I[[priming_failure::incomingBuffer::elements,u]]))
      or (pump_hpt@u and (exists v~Item that v in I[[pump_hpt::incomingBuffer::elements,u]]))
      or (defective_btty@u and (exists v~Item that v in I[[defective_btty::incomingBuffer::elements,u]]))
      or (low_battery_warning@u and (exists v~Item that v in I[[low_battery_warning::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and low_res@now)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentWarning := iPCA_Types::WarningType::Low_Reservoir]>> for assignment (Assignment, wp) in lr.2.1.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::lr.2.1.1
By: Assignment
P [712] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and low_res@now >>
S [724] ->
Q [721] << (WarningType::Low_Reservoir) = WarningType::Low_Reservoir >>
``` -/
theorem «lr.2.1.1.1» :
    holds (cond% << lr_2_1_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and low_res@now)
    implies
    ((WarningType::Low_Reservoir) = WarningType::Low_Reservoir)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[warning.itm.value := iPCA_Types::WarningType::Low_Reservoir]>> for assignment (Assignment, wp) in lr.2.2.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::lr.2.2.1
By: Assignment
P [712] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and low_res@now >>
S [729] ->
Q [730] << (WarningType::Low_Reservoir) = WarningType::Low_Reservoir >>
``` -/
theorem «lr.2.2.1.1» :
    holds (cond% << lr_2_2_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and low_res@now)
    implies
    ((WarningType::Low_Reservoir) = WarningType::Low_Reservoir)) >>) := by
  po_tauto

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

/-- Alarm_Thread.i: <<P>> -> <<Q>> for input on port priming_failure (Accept) in pf.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::pf.1
By: Accept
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
S [749] ->
Q [750] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and priming_failure@now >>
``` -/
theorem «pf.1.1» :
    holds (cond% << pf_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion,quit,normal~Occurrence :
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
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
      and (priming_failure@now and (exists v~Item that v in I[[priming_failure::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(normal) ., now are not ((max_dose_warning@u
      and (exists v~Item that v in I[[max_dose_warning::incomingBuffer::elements,u]]))
      or (hard_limit_violation@u and (exists v~Item that v in I[[hard_limit_violation::incomingBuffer::elements,u]]))
      or (empty_res@u and (exists v~Item that v in I[[empty_res::incomingBuffer::elements,u]]))
      or (low_res@u and (exists v~Item that v in I[[low_res::incomingBuffer::elements,u]]))
      or (priming_failure@u and (exists v~Item that v in I[[priming_failure::incomingBuffer::elements,u]]))
      or (pump_hpt@u and (exists v~Item that v in I[[pump_hpt::incomingBuffer::elements,u]]))
      or (defective_btty@u and (exists v~Item that v in I[[defective_btty::incomingBuffer::elements,u]]))
      or (low_battery_warning@u and (exists v~Item that v in I[[low_battery_warning::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and priming_failure@now)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentWarning := iPCA_Types::WarningType::Priming_Failure]>> for assignment (Assignment, wp) in pf.2.1.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::pf.2.1.1
By: Assignment
P [750] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and priming_failure@now >>
S [762] ->
Q [759] << (WarningType::Priming_Failure) = WarningType::Priming_Failure >>
``` -/
theorem «pf.2.1.1.1» :
    holds (cond% << pf_2_1_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and priming_failure@now)
    implies
    ((WarningType::Priming_Failure) = WarningType::Priming_Failure)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[warning.itm.value := iPCA_Types::WarningType::Priming_Failure]>> for assignment (Assignment, wp) in pf.2.2.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::pf.2.2.1
By: Assignment
P [750] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and priming_failure@now >>
S [767] ->
Q [768] << (WarningType::Priming_Failure) = WarningType::Priming_Failure >>
``` -/
theorem «pf.2.2.1.1» :
    holds (cond% << pf_2_2_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and priming_failure@now)
    implies
    ((WarningType::Priming_Failure) = WarningType::Priming_Failure)) >>) := by
  po_tauto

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

/-- Alarm_Thread.i: <<P>> -> <<Q>> for input on port pump_hpt (Accept) in ph.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::ph.1
By: Accept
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
S [787] ->
Q [788] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and pump_hpt@now >>
``` -/
theorem «ph.1.1» :
    holds (cond% << ph_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion,quit,normal~Occurrence :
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
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
      and (pump_hpt@now and (exists v~Item that v in I[[pump_hpt::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(normal) ., now are not ((max_dose_warning@u
      and (exists v~Item that v in I[[max_dose_warning::incomingBuffer::elements,u]]))
      or (hard_limit_violation@u and (exists v~Item that v in I[[hard_limit_violation::incomingBuffer::elements,u]]))
      or (empty_res@u and (exists v~Item that v in I[[empty_res::incomingBuffer::elements,u]]))
      or (low_res@u and (exists v~Item that v in I[[low_res::incomingBuffer::elements,u]]))
      or (priming_failure@u and (exists v~Item that v in I[[priming_failure::incomingBuffer::elements,u]]))
      or (pump_hpt@u and (exists v~Item that v in I[[pump_hpt::incomingBuffer::elements,u]]))
      or (defective_btty@u and (exists v~Item that v in I[[defective_btty::incomingBuffer::elements,u]]))
      or (low_battery_warning@u and (exists v~Item that v in I[[low_battery_warning::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and pump_hpt@now)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentAlarm := iPCA_Types::AlarmType::Pump_Overheated]>> for assignment (Assignment, wp) in ph.2.1.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::ph.2.1.1
By: Assignment
P [788] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and pump_hpt@now >>
S [801] ->
Q [798] << (AlarmType::Pump_Overheated) = AlarmType::Pump_Overheated >>
``` -/
theorem «ph.2.1.1.1» :
    holds (cond% << ph_2_1_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and pump_hpt@now)
    implies
    ((AlarmType::Pump_Overheated) = AlarmType::Pump_Overheated)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[alarm.itm.value := iPCA_Types::AlarmType::Pump_Overheated]>> for assignment (Assignment, wp) in ph.2.2.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::ph.2.2.1
By: Assignment
P [788] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and pump_hpt@now >>
S [806] ->
Q [807] << (AlarmType::Pump_Overheated) = AlarmType::Pump_Overheated >>
``` -/
theorem «ph.2.2.1.1» :
    holds (cond% << ph_2_2_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and pump_hpt@now)
    implies
    ((AlarmType::Pump_Overheated) = AlarmType::Pump_Overheated)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<M(stop_pumping_completely)>> for output on event port stop_pumping_completely (SendEventPort) in ph.2.3.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::ph.2.3.1
By: SendEventPort
P [788] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and pump_hpt@now >>
S [814] ->
Q [372] << STOP_PUMP() >>
``` -/
theorem «ph.2.3.1.1» :
    holds (cond% << ph_2_3_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and pump_hpt@now)
    implies
    ((I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true or (realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]])) or I[[iPCA_Assertions::TM_FAIL,now]] = true
      or I[[iPCA_Assertions::RAM_FAIL,now]] = true or I[[iPCA_Assertions::ROM_FAIL,now]] = true
      or I[[iPCA_Assertions::CPU_FAIL,now]] = true or I[[iPCA_Assertions::AIR_IN_LINE,now]] = true
      or I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true or I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true
      or I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the pump overheated (pump_hpt's assumption), a disjunct of STOP_PUMP()
  exact Or.inl (hA.2.2.2.2.1 hP.2.2)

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

/-- Alarm_Thread.i: <<P>> -> <<Q>> for input on port defective_btty (Accept) in d.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::d.1
By: Accept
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
S [832] ->
Q [833] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and defective_btty@now >>
``` -/
theorem «d.1.1» :
    holds (cond% << d_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion,quit,normal~Occurrence :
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
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
      and (defective_btty@now and (exists v~Item that v in I[[defective_btty::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(normal) ., now are not ((max_dose_warning@u
      and (exists v~Item that v in I[[max_dose_warning::incomingBuffer::elements,u]]))
      or (hard_limit_violation@u and (exists v~Item that v in I[[hard_limit_violation::incomingBuffer::elements,u]]))
      or (empty_res@u and (exists v~Item that v in I[[empty_res::incomingBuffer::elements,u]]))
      or (low_res@u and (exists v~Item that v in I[[low_res::incomingBuffer::elements,u]]))
      or (priming_failure@u and (exists v~Item that v in I[[priming_failure::incomingBuffer::elements,u]]))
      or (pump_hpt@u and (exists v~Item that v in I[[pump_hpt::incomingBuffer::elements,u]]))
      or (defective_btty@u and (exists v~Item that v in I[[defective_btty::incomingBuffer::elements,u]]))
      or (low_battery_warning@u and (exists v~Item that v in I[[low_battery_warning::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and defective_btty@now)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentAlarm := iPCA_Types::AlarmType::Defective_Battery]>> for assignment (Assignment, wp) in d.2.1.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::d.2.1.1
By: Assignment
P [833] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and defective_btty@now >>
S [846] ->
Q [843] << (AlarmType::Defective_Battery) = AlarmType::Defective_Battery >>
``` -/
theorem «d.2.1.1.1» :
    holds (cond% << d_2_1_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and defective_btty@now)
    implies
    ((AlarmType::Defective_Battery) = AlarmType::Defective_Battery)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[alarm.itm.value := iPCA_Types::AlarmType::Defective_Battery]>> for assignment (Assignment, wp) in d.2.2.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::d.2.2.1
By: Assignment
P [833] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and defective_btty@now >>
S [851] ->
Q [852] << (AlarmType::Defective_Battery) = AlarmType::Defective_Battery >>
``` -/
theorem «d.2.2.1.1» :
    holds (cond% << d_2_2_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and defective_btty@now)
    implies
    ((AlarmType::Defective_Battery) = AlarmType::Defective_Battery)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<M(stop_pumping_completely)>> for output on event port stop_pumping_completely (SendEventPort) in d.2.3.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::d.2.3.1
By: SendEventPort
P [833] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and defective_btty@now >>
S [859] ->
Q [372] << STOP_PUMP() >>
``` -/
theorem «d.2.3.1.1» :
    holds (cond% << d_2_3_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and defective_btty@now)
    implies
    ((I[[iPCA_Assertions::PUMP_OVERHEATED,now]] = true or (realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) <
      realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]])) or I[[iPCA_Assertions::TM_FAIL,now]] = true
      or I[[iPCA_Assertions::RAM_FAIL,now]] = true or I[[iPCA_Assertions::ROM_FAIL,now]] = true
      or I[[iPCA_Assertions::CPU_FAIL,now]] = true or I[[iPCA_Assertions::AIR_IN_LINE,now]] = true
      or I[[iPCA_Assertions::UPSTREAM_OCCLUSION,now]] = true or I[[iPCA_Assertions::DOWNSTREAM_OCCLUSION,now]] = true
      or I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a defective battery (defective_btty's assumption), a disjunct of STOP_PUMP()
  exact Or.inr (Or.inl (hA.2.2.2.2.2.2.2.2.2.2.1 hP.2.2))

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

/-- Alarm_Thread.i: <<P>> -> <<Q>> for input on port low_battery_warning (Accept) in btlo.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::btlo.1
By: Accept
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
S [877] ->
Q [878] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and low_battery_warning@now >>
``` -/
theorem «btlo.1.1» :
    holds (cond% << btlo_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion,quit,normal~Occurrence :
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
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
      and (low_battery_warning@now and (exists v~Item that v in I[[low_battery_warning::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(normal) ., now are not ((max_dose_warning@u
      and (exists v~Item that v in I[[max_dose_warning::incomingBuffer::elements,u]]))
      or (hard_limit_violation@u and (exists v~Item that v in I[[hard_limit_violation::incomingBuffer::elements,u]]))
      or (empty_res@u and (exists v~Item that v in I[[empty_res::incomingBuffer::elements,u]]))
      or (low_res@u and (exists v~Item that v in I[[low_res::incomingBuffer::elements,u]]))
      or (priming_failure@u and (exists v~Item that v in I[[priming_failure::incomingBuffer::elements,u]]))
      or (pump_hpt@u and (exists v~Item that v in I[[pump_hpt::incomingBuffer::elements,u]]))
      or (defective_btty@u and (exists v~Item that v in I[[defective_btty::incomingBuffer::elements,u]]))
      or (low_battery_warning@u and (exists v~Item that v in I[[low_battery_warning::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and low_battery_warning@now)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentAlarm := iPCA_Types::AlarmType::Low_Battery]>> for assignment (Assignment, wp) in btlo.2.1.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::btlo.2.1.1
By: Assignment
P [878] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and low_battery_warning@now >>
S [891] ->
Q [888] << (AlarmType::Low_Battery) = AlarmType::Low_Battery >>
``` -/
theorem «btlo.2.1.1.1» :
    holds (cond% << btlo_2_1_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and low_battery_warning@now)
    implies
    ((AlarmType::Low_Battery) = AlarmType::Low_Battery)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[alarm.itm.value := iPCA_Types::AlarmType::Low_Battery]>> for assignment (Assignment, wp) in btlo.2.2.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::btlo.2.2.1
By: Assignment
P [878] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and low_battery_warning@now >>
S [896] ->
Q [897] << (AlarmType::Low_Battery) = AlarmType::Low_Battery >>
``` -/
theorem «btlo.2.2.1.1» :
    holds (cond% << btlo_2_2_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and low_battery_warning@now)
    implies
    ((AlarmType::Low_Battery) = AlarmType::Low_Battery)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<M(pump_at_KVO_rate)>> for output on event port pump_at_KVO_rate (SendEventPort) in btlo.2.3.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::btlo.2.3.1
By: SendEventPort
P [878] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
               and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning
               and low_battery_warning@now >>
S [904] ->
Q [377] << PUMP_KVO() >>
``` -/
theorem «btlo.2.3.1.1» :
    holds (cond% << btlo_2_3_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and low_battery_warning@now)
    implies
    ((I[[iPCA_Assertions::BASAL_OVER_INFUSION,now]] = true or I[[iPCA_Assertions::BOLUS_OVER_INFUSION,now]] = true
      or I[[iPCA_Assertions::SQUARE_OVER_INFUSION,now]] = true or I[[iPCA_Assertions::MAX_DOSE_INFUSED,now]] = true
      or (realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]) < realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]]))))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a low battery (low_battery_warning's assumption), a disjunct of PUMP_KVO()
  exact Or.inr (Or.inr (Or.inr (Or.inr (hA.2.2.2.2.2.2.2.2.2.2.2.1 hP.2.2))))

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

/-- Alarm_Thread.i: <<P>> -> <<Q>> for input on port cp_reset_alarm (Accept) in reset_max_dose.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_max_dose.1
By: Accept
P [523] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(max_dose) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [922] ->
Q [923] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
               and cp_reset_alarm@now >>
``` -/
theorem «reset_max_dose.1.1» :
    holds (cond% << reset_max_dose_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion,max_dose~Occurrence :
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
    (((I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour)
      and (cp_reset_alarm@now and (exists v~Item that v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(max_dose) ., now are not (cp_reset_alarm@u
      and (exists v~Item that v in I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
    implies
    (I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour and cp_reset_alarm@now)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentWarning := iPCA_Types::WarningType::No_Warning]>> for assignment (Assignment, wp) in reset_max_dose.2.1.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_max_dose.2.1.1
By: Assignment
P [923] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
               and cp_reset_alarm@now >>
S [936] ->
Q [933] << (WarningType::No_Warning) = WarningType::No_Warning >>
``` -/
theorem «reset_max_dose.2.1.1.1» :
    holds (cond% << reset_max_dose_2_1_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour and cp_reset_alarm@now)
    implies
    ((WarningType::No_Warning) = WarningType::No_Warning)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[warning.itm.value := iPCA_Types::WarningType::No_Warning]>> for assignment (Assignment, wp) in reset_max_dose.2.2.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_max_dose.2.2.1
By: Assignment
P [923] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
               and cp_reset_alarm@now >>
S [941] ->
Q [942] << (WarningType::No_Warning) = WarningType::No_Warning >>
``` -/
theorem «reset_max_dose.2.2.1.1» :
    holds (cond% << reset_max_dose_2_2_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour and cp_reset_alarm@now)
    implies
    ((WarningType::No_Warning) = WarningType::No_Warning)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentAlarm := iPCA_Types::AlarmType::No_Alarm]>> for assignment (Assignment, wp) in reset_max_dose.2.3.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_max_dose.2.3.1
By: Assignment
P [923] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
               and cp_reset_alarm@now >>
S [951] ->
Q [948] << (AlarmType::No_Alarm) = AlarmType::No_Alarm >>
``` -/
theorem «reset_max_dose.2.3.1.1» :
    holds (cond% << reset_max_dose_2_3_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour and cp_reset_alarm@now)
    implies
    ((AlarmType::No_Alarm) = AlarmType::No_Alarm)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[alarm.itm.value := iPCA_Types::AlarmType::No_Alarm]>> for assignment (Assignment, wp) in reset_max_dose.2.4.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_max_dose.2.4.1
By: Assignment
P [923] << I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour
               and cp_reset_alarm@now >>
S [956] ->
Q [957] << (AlarmType::No_Alarm) = AlarmType::No_Alarm >>
``` -/
theorem «reset_max_dose.2.4.1.1» :
    holds (cond% << reset_max_dose_2_4_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentWarning,now]] = WarningType::at_max_drug_per_hour and cp_reset_alarm@now)
    implies
    ((AlarmType::No_Alarm) = AlarmType::No_Alarm)) >>) := by
  po_tauto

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

/-- Alarm_Thread.i: <<P>> -> <<Q>> for input on port cp_reset_alarm (Accept) in reset_hard_limit.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_hard_limit.1
By: Accept
P [526] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(hard_limit) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [978] ->
Q [979] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated
               and cp_reset_alarm@now >>
``` -/
theorem «reset_hard_limit.1.1» :
    holds (cond% << reset_hard_limit_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion,hard_limit~Occurrence :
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
    (((I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated)
      and (cp_reset_alarm@now and (exists v~Item that v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(hard_limit) ., now are not
      (cp_reset_alarm@u and (exists v~Item that v in I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
    implies
    (I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated and cp_reset_alarm@now)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentWarning := iPCA_Types::WarningType::No_Warning]>> for assignment (Assignment, wp) in reset_hard_limit.2.1.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_hard_limit.2.1.1
By: Assignment
P [979] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated
               and cp_reset_alarm@now >>
S [992] ->
Q [989] << (WarningType::No_Warning) = WarningType::No_Warning >>
``` -/
theorem «reset_hard_limit.2.1.1.1» :
    holds (cond% << reset_hard_limit_2_1_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated and cp_reset_alarm@now)
    implies
    ((WarningType::No_Warning) = WarningType::No_Warning)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[warning.itm.value := iPCA_Types::WarningType::No_Warning]>> for assignment (Assignment, wp) in reset_hard_limit.2.2.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_hard_limit.2.2.1
By: Assignment
P [979] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated
               and cp_reset_alarm@now >>
S [997] ->
Q [998] << (WarningType::No_Warning) = WarningType::No_Warning >>
``` -/
theorem «reset_hard_limit.2.2.1.1» :
    holds (cond% << reset_hard_limit_2_2_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated and cp_reset_alarm@now)
    implies
    ((WarningType::No_Warning) = WarningType::No_Warning)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentAlarm := iPCA_Types::AlarmType::No_Alarm]>> for assignment (Assignment, wp) in reset_hard_limit.2.3.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_hard_limit.2.3.1
By: Assignment
P [979] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated
               and cp_reset_alarm@now >>
S [1007] ->
Q [1004] << (AlarmType::No_Alarm) = AlarmType::No_Alarm >>
``` -/
theorem «reset_hard_limit.2.3.1.1» :
    holds (cond% << reset_hard_limit_2_3_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated and cp_reset_alarm@now)
    implies
    ((AlarmType::No_Alarm) = AlarmType::No_Alarm)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[alarm.itm.value := iPCA_Types::AlarmType::No_Alarm]>> for assignment (Assignment, wp) in reset_hard_limit.2.4.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_hard_limit.2.4.1
By: Assignment
P [979] << I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated
               and cp_reset_alarm@now >>
S [1012] ->
Q [1013] << (AlarmType::No_Alarm) = AlarmType::No_Alarm >>
``` -/
theorem «reset_hard_limit.2.4.1.1» :
    holds (cond% << reset_hard_limit_2_4_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentWarning,now]] = WarningType::hard_limit_violated and cp_reset_alarm@now)
    implies
    ((AlarmType::No_Alarm) = AlarmType::No_Alarm)) >>) := by
  po_tauto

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

/-- Alarm_Thread.i: <<P>> -> <<Q>> for input on port cp_reset_alarm (Accept) in reset_empty.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_empty.1
By: Accept
P [529] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(empty) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [1034] ->
Q [1035] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir
                and cp_reset_alarm@now >>
``` -/
theorem «reset_empty.1.1» :
    holds (cond% << reset_empty_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion,empty~Occurrence :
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
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir)
      and (cp_reset_alarm@now and (exists v~Item that v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(empty) ., now are not (cp_reset_alarm@u
      and (exists v~Item that v in I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir and cp_reset_alarm@now)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentWarning := iPCA_Types::WarningType::No_Warning]>> for assignment (Assignment, wp) in reset_empty.2.1.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_empty.2.1.1
By: Assignment
P [1035] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir
                and cp_reset_alarm@now >>
S [1048] ->
Q [1045] << (WarningType::No_Warning) = WarningType::No_Warning >>
``` -/
theorem «reset_empty.2.1.1.1» :
    holds (cond% << reset_empty_2_1_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir and cp_reset_alarm@now)
    implies
    ((WarningType::No_Warning) = WarningType::No_Warning)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[warning.itm.value := iPCA_Types::WarningType::No_Warning]>> for assignment (Assignment, wp) in reset_empty.2.2.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_empty.2.2.1
By: Assignment
P [1035] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir
                and cp_reset_alarm@now >>
S [1053] ->
Q [1054] << (WarningType::No_Warning) = WarningType::No_Warning >>
``` -/
theorem «reset_empty.2.2.1.1» :
    holds (cond% << reset_empty_2_2_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir and cp_reset_alarm@now)
    implies
    ((WarningType::No_Warning) = WarningType::No_Warning)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentAlarm := iPCA_Types::AlarmType::No_Alarm]>> for assignment (Assignment, wp) in reset_empty.2.3.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_empty.2.3.1
By: Assignment
P [1035] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir
                and cp_reset_alarm@now >>
S [1063] ->
Q [1060] << (AlarmType::No_Alarm) = AlarmType::No_Alarm >>
``` -/
theorem «reset_empty.2.3.1.1» :
    holds (cond% << reset_empty_2_3_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir and cp_reset_alarm@now)
    implies
    ((AlarmType::No_Alarm) = AlarmType::No_Alarm)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[alarm.itm.value := iPCA_Types::AlarmType::No_Alarm]>> for assignment (Assignment, wp) in reset_empty.2.4.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_empty.2.4.1
By: Assignment
P [1035] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir
                and cp_reset_alarm@now >>
S [1068] ->
Q [1069] << (AlarmType::No_Alarm) = AlarmType::No_Alarm >>
``` -/
theorem «reset_empty.2.4.1.1» :
    holds (cond% << reset_empty_2_4_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Empty_Reservoir and cp_reset_alarm@now)
    implies
    ((AlarmType::No_Alarm) = AlarmType::No_Alarm)) >>) := by
  po_tauto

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

/-- Alarm_Thread.i: <<P>> -> <<Q>> for input on port cp_reset_alarm (Accept) in reset_low.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_low.1
By: Accept
P [532] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(low) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [1090] ->
Q [1091] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir
                and cp_reset_alarm@now >>
``` -/
theorem «reset_low.1.1» :
    holds (cond% << reset_low_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion,low~Occurrence :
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
    (((I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir)
      and (cp_reset_alarm@now and (exists v~Item that v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(low) ., now are not (cp_reset_alarm@u
      and (exists v~Item that v in I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
    implies
    (I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir and cp_reset_alarm@now)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentWarning := iPCA_Types::WarningType::No_Warning]>> for assignment (Assignment, wp) in reset_low.2.1.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_low.2.1.1
By: Assignment
P [1091] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir
                and cp_reset_alarm@now >>
S [1104] ->
Q [1101] << (WarningType::No_Warning) = WarningType::No_Warning >>
``` -/
theorem «reset_low.2.1.1.1» :
    holds (cond% << reset_low_2_1_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir and cp_reset_alarm@now)
    implies
    ((WarningType::No_Warning) = WarningType::No_Warning)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[warning.itm.value := iPCA_Types::WarningType::No_Warning]>> for assignment (Assignment, wp) in reset_low.2.2.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_low.2.2.1
By: Assignment
P [1091] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir
                and cp_reset_alarm@now >>
S [1109] ->
Q [1110] << (WarningType::No_Warning) = WarningType::No_Warning >>
``` -/
theorem «reset_low.2.2.1.1» :
    holds (cond% << reset_low_2_2_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir and cp_reset_alarm@now)
    implies
    ((WarningType::No_Warning) = WarningType::No_Warning)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentAlarm := iPCA_Types::AlarmType::No_Alarm]>> for assignment (Assignment, wp) in reset_low.2.3.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_low.2.3.1
By: Assignment
P [1091] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir
                and cp_reset_alarm@now >>
S [1119] ->
Q [1116] << (AlarmType::No_Alarm) = AlarmType::No_Alarm >>
``` -/
theorem «reset_low.2.3.1.1» :
    holds (cond% << reset_low_2_3_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir and cp_reset_alarm@now)
    implies
    ((AlarmType::No_Alarm) = AlarmType::No_Alarm)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[alarm.itm.value := iPCA_Types::AlarmType::No_Alarm]>> for assignment (Assignment, wp) in reset_low.2.4.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_low.2.4.1
By: Assignment
P [1091] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir
                and cp_reset_alarm@now >>
S [1124] ->
Q [1125] << (AlarmType::No_Alarm) = AlarmType::No_Alarm >>
``` -/
theorem «reset_low.2.4.1.1» :
    holds (cond% << reset_low_2_4_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentWarning,now]] = WarningType::Low_Reservoir and cp_reset_alarm@now)
    implies
    ((AlarmType::No_Alarm) = AlarmType::No_Alarm)) >>) := by
  po_tauto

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

/-- Alarm_Thread.i: <<P>> -> <<Q>> for input on port cp_reset_alarm (Accept) in reset_prime_fail.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_prime_fail.1
By: Accept
P [535] << (I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(prime_fail) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [1146] ->
Q [1147] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure
                and cp_reset_alarm@now >>
``` -/
theorem «reset_prime_fail.1.1» :
    holds (cond% << reset_prime_fail_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion,prime_fail~Occurrence :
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
    (((I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure)
      and (cp_reset_alarm@now and (exists v~Item that v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(prime_fail) ., now are not
      (cp_reset_alarm@u and (exists v~Item that v in I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
    implies
    (I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure and cp_reset_alarm@now)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentWarning := iPCA_Types::WarningType::No_Warning]>> for assignment (Assignment, wp) in reset_prime_fail.2.1.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_prime_fail.2.1.1
By: Assignment
P [1147] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure
                and cp_reset_alarm@now >>
S [1160] ->
Q [1157] << (WarningType::No_Warning) = WarningType::No_Warning >>
``` -/
theorem «reset_prime_fail.2.1.1.1» :
    holds (cond% << reset_prime_fail_2_1_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure and cp_reset_alarm@now)
    implies
    ((WarningType::No_Warning) = WarningType::No_Warning)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[warning.itm.value := iPCA_Types::WarningType::No_Warning]>> for assignment (Assignment, wp) in reset_prime_fail.2.2.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_prime_fail.2.2.1
By: Assignment
P [1147] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure
                and cp_reset_alarm@now >>
S [1165] ->
Q [1166] << (WarningType::No_Warning) = WarningType::No_Warning >>
``` -/
theorem «reset_prime_fail.2.2.1.1» :
    holds (cond% << reset_prime_fail_2_2_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure and cp_reset_alarm@now)
    implies
    ((WarningType::No_Warning) = WarningType::No_Warning)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentAlarm := iPCA_Types::AlarmType::No_Alarm]>> for assignment (Assignment, wp) in reset_prime_fail.2.3.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_prime_fail.2.3.1
By: Assignment
P [1147] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure
                and cp_reset_alarm@now >>
S [1175] ->
Q [1172] << (AlarmType::No_Alarm) = AlarmType::No_Alarm >>
``` -/
theorem «reset_prime_fail.2.3.1.1» :
    holds (cond% << reset_prime_fail_2_3_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure and cp_reset_alarm@now)
    implies
    ((AlarmType::No_Alarm) = AlarmType::No_Alarm)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[alarm.itm.value := iPCA_Types::AlarmType::No_Alarm]>> for assignment (Assignment, wp) in reset_prime_fail.2.4.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_prime_fail.2.4.1
By: Assignment
P [1147] << I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure
                and cp_reset_alarm@now >>
S [1180] ->
Q [1181] << (AlarmType::No_Alarm) = AlarmType::No_Alarm >>
``` -/
theorem «reset_prime_fail.2.4.1.1» :
    holds (cond% << reset_prime_fail_2_4_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentWarning,now]] = WarningType::Priming_Failure and cp_reset_alarm@now)
    implies
    ((AlarmType::No_Alarm) = AlarmType::No_Alarm)) >>) := by
  po_tauto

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

/-- Alarm_Thread.i: <<P>> -> <<Q>> for input on port cp_reset_alarm (Accept) in reset_pump_hot.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_pump_hot.1
By: Accept
P [538] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(pump_hot) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [1202] ->
Q [1203] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated
                and cp_reset_alarm@now >>
``` -/
theorem «reset_pump_hot.1.1» :
    holds (cond% << reset_pump_hot_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion,pump_hot~Occurrence :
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
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated)
      and (cp_reset_alarm@now and (exists v~Item that v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(pump_hot) ., now are not (cp_reset_alarm@u
      and (exists v~Item that v in I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated and cp_reset_alarm@now)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentWarning := iPCA_Types::WarningType::No_Warning]>> for assignment (Assignment, wp) in reset_pump_hot.2.1.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_pump_hot.2.1.1
By: Assignment
P [1203] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated
                and cp_reset_alarm@now >>
S [1216] ->
Q [1213] << (WarningType::No_Warning) = WarningType::No_Warning >>
``` -/
theorem «reset_pump_hot.2.1.1.1» :
    holds (cond% << reset_pump_hot_2_1_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated and cp_reset_alarm@now)
    implies
    ((WarningType::No_Warning) = WarningType::No_Warning)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[warning.itm.value := iPCA_Types::WarningType::No_Warning]>> for assignment (Assignment, wp) in reset_pump_hot.2.2.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_pump_hot.2.2.1
By: Assignment
P [1203] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated
                and cp_reset_alarm@now >>
S [1221] ->
Q [1222] << (WarningType::No_Warning) = WarningType::No_Warning >>
``` -/
theorem «reset_pump_hot.2.2.1.1» :
    holds (cond% << reset_pump_hot_2_2_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated and cp_reset_alarm@now)
    implies
    ((WarningType::No_Warning) = WarningType::No_Warning)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentAlarm := iPCA_Types::AlarmType::No_Alarm]>> for assignment (Assignment, wp) in reset_pump_hot.2.3.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_pump_hot.2.3.1
By: Assignment
P [1203] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated
                and cp_reset_alarm@now >>
S [1231] ->
Q [1228] << (AlarmType::No_Alarm) = AlarmType::No_Alarm >>
``` -/
theorem «reset_pump_hot.2.3.1.1» :
    holds (cond% << reset_pump_hot_2_3_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated and cp_reset_alarm@now)
    implies
    ((AlarmType::No_Alarm) = AlarmType::No_Alarm)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[alarm.itm.value := iPCA_Types::AlarmType::No_Alarm]>> for assignment (Assignment, wp) in reset_pump_hot.2.4.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_pump_hot.2.4.1
By: Assignment
P [1203] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated
                and cp_reset_alarm@now >>
S [1236] ->
Q [1237] << (AlarmType::No_Alarm) = AlarmType::No_Alarm >>
``` -/
theorem «reset_pump_hot.2.4.1.1» :
    holds (cond% << reset_pump_hot_2_4_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Pump_Overheated and cp_reset_alarm@now)
    implies
    ((AlarmType::No_Alarm) = AlarmType::No_Alarm)) >>) := by
  po_tauto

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

/-- Alarm_Thread.i: <<P>> -> <<Q>> for input on port cp_reset_alarm (Accept) in reset_btty.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_btty.1
By: Accept
P [541] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
               or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
           and (cp_reset_alarm@now and (exists v~Item that
                                          v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(btty) ., now are
                  not (cp_reset_alarm@u and (exists v~Item that
                                               v in
                                                  I[[cp_reset_alarm::incomingBuffer::elements,u]])))
                                                   >>
S [1258] ->
Q [1259] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
                or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
                and cp_reset_alarm@now >>
``` -/
theorem «reset_btty.1.1» :
    holds (cond% << reset_btty_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion,btty~Occurrence :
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
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
      or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
      and (cp_reset_alarm@now and (exists v~Item that v in I[[cp_reset_alarm::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(btty) ., now are not (cp_reset_alarm@u
      and (exists v~Item that v in I[[cp_reset_alarm::incomingBuffer::elements,u]]))))
    implies
    ((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
      or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery) and cp_reset_alarm@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- a projection of the precondition
  exact ⟨hP.1, hP.2.1.1⟩

/-- Alarm_Thread.i: <<P>> -> <<Q[currentWarning := iPCA_Types::WarningType::No_Warning]>> for assignment (Assignment, wp) in reset_btty.2.1.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_btty.2.1.1
By: Assignment
P [1259] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
                or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
                and cp_reset_alarm@now >>
S [1273] ->
Q [1270] << (WarningType::No_Warning) = WarningType::No_Warning >>
``` -/
theorem «reset_btty.2.1.1.1» :
    holds (cond% << reset_btty_2_1_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
      or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery) and cp_reset_alarm@now)
    implies
    ((WarningType::No_Warning) = WarningType::No_Warning)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[warning.itm.value := iPCA_Types::WarningType::No_Warning]>> for assignment (Assignment, wp) in reset_btty.2.2.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_btty.2.2.1
By: Assignment
P [1259] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
                or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
                and cp_reset_alarm@now >>
S [1278] ->
Q [1279] << (WarningType::No_Warning) = WarningType::No_Warning >>
``` -/
theorem «reset_btty.2.2.1.1» :
    holds (cond% << reset_btty_2_2_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
      or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery) and cp_reset_alarm@now)
    implies
    ((WarningType::No_Warning) = WarningType::No_Warning)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[currentAlarm := iPCA_Types::AlarmType::No_Alarm]>> for assignment (Assignment, wp) in reset_btty.2.3.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_btty.2.3.1
By: Assignment
P [1259] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
                or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
                and cp_reset_alarm@now >>
S [1288] ->
Q [1285] << (AlarmType::No_Alarm) = AlarmType::No_Alarm >>
``` -/
theorem «reset_btty.2.3.1.1» :
    holds (cond% << reset_btty_2_3_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
      or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery) and cp_reset_alarm@now)
    implies
    ((AlarmType::No_Alarm) = AlarmType::No_Alarm)) >>) := by
  po_tauto

/-- Alarm_Thread.i: <<P>> -> <<Q[alarm.itm.value := iPCA_Types::AlarmType::No_Alarm]>> for assignment (Assignment, wp) in reset_btty.2.4.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::reset_btty.2.4.1
By: Assignment
P [1259] << (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
                or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery)
                and cp_reset_alarm@now >>
S [1293] ->
Q [1294] << (AlarmType::No_Alarm) = AlarmType::No_Alarm >>
``` -/
theorem «reset_btty.2.4.1.1» :
    holds (cond% << reset_btty_2_4_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion~Occurrence :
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
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Defective_Battery
      or I[[Alarm_Thread::currentAlarm,now]] = AlarmType::Low_Battery) and cp_reset_alarm@now)
    implies
    ((AlarmType::No_Alarm) = AlarmType::No_Alarm)) >>) := by
  po_tauto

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

/-- Alarm_Thread.i: <<P>> -> <<Q>> for input on port quit (Accept) in quit_normal.1

`P implies Q` at every instant `now`.

```
From: Alarm_Thread.i::quit_normal.1
By: Accept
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
S [1315] ->
Q [1316] << I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
                and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and quit@now >>
``` -/
theorem «quit_normal.1.1» :
    holds (cond% << quit_normal_1_1 : max_dose_warning,hard_limit_violation,empty_res,low_res,pump_hpt,upstream_occlusion,downstream_occlusion,priming_failure,cp_reset_alarm,drug_not_in_library,defective_btty,low_battery_warning,voltage_oor,basal_overinfusion,bolus_overinfusion,square_bolus_overinfusion,basal_underinfusion,bolus_underinfusion,square_bolus_underinfusion,quit,normal~Occurrence :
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
    (((I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning)
      and (quit@now and (exists v~Item that v in I[[quit::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(normal) ., now are not ((max_dose_warning@u
      and (exists v~Item that v in I[[max_dose_warning::incomingBuffer::elements,u]]))
      or (hard_limit_violation@u and (exists v~Item that v in I[[hard_limit_violation::incomingBuffer::elements,u]]))
      or (empty_res@u and (exists v~Item that v in I[[empty_res::incomingBuffer::elements,u]]))
      or (low_res@u and (exists v~Item that v in I[[low_res::incomingBuffer::elements,u]]))
      or (priming_failure@u and (exists v~Item that v in I[[priming_failure::incomingBuffer::elements,u]]))
      or (pump_hpt@u and (exists v~Item that v in I[[pump_hpt::incomingBuffer::elements,u]]))
      or (defective_btty@u and (exists v~Item that v in I[[defective_btty::incomingBuffer::elements,u]]))
      or (low_battery_warning@u and (exists v~Item that v in I[[low_battery_warning::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    (I[[Alarm_Thread::currentAlarm,now]] = AlarmType::No_Alarm
      and I[[Alarm_Thread::currentWarning,now]] = WarningType::No_Warning and quit@now)) >>) := by
  po_tauto

end AT_2.Alarm_Thread.i
