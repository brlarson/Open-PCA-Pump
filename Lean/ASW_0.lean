import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# ASW_0:  verification conditions of ../iPCA_Operation_Threads.sysml, ../BLESS_Types.sysml, ../Physical_Types.sysml, ../Platform/Abstract_Devices.sysml, ../Platform/Buses.sysml, ../Platform/CPAL.sysml, ../Platform/Communications.sysml, ../Platform/Device_Drivers.sysml, ../Platform/Feature_Groups.sysml, ../Platform/Functional.sysml, ../Platform/Hardware.sysml, ../Platform/Human_Machine_Interface.sysml, ../Platform/Logging.sysml, ../Platform/Operation.sysml, ../Platform/Peripherals.sysml, ../Platform/Platform.sysml, ../Platform/Platform_Properties.sysml, ../Platform/Safety.sysml, ../Platform/Security.sysml, ../Platform/Separation.sysml, ../Platform/Services.sysml, ../Platform/Storage_Services.sysml, ../iPCA_Assertions.sysml, ../iPCA_Boss.sysml, ../iPCA_Buses.sysml, ../iPCA_Communication.sysml, ../iPCA_Context.sysml, ../iPCA_Control_Panel.sysml, ../iPCA_Drug_Library.sysml, ../iPCA_Feature_Groups.sysml, ../iPCA_HMI.sysml, ../iPCA_Hardware.sysml, ../iPCA_Hazard_Sets.sysml, ../iPCA_Medical_Device.sysml, ../iPCA_Operation.sysml, ../iPCA_Peripherals.sysml, ../iPCA_Power.sysml, ../iPCA_Properties.sysml, ../iPCA_Safety.sysml, ../iPCA_Security.sysml, ../iPCA_Services.sysml, ../iPCA_Types.sysml

Generated from `ASW_0.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace ASW_0.Alert_Sequence_Watcher.i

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

/-! ### Alert_Sequence_Watcher.i::hear_alarm

Alert_Sequence_Watcher.i: <<M(watching) and x>> A <<M(heard_alarm)>> for hear_alarm: watching-[x]->heard_alarm{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2008] << (alarm@now and (exists v~Item that
                              v in I[[alarm::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(watching) ., now are
                   not ((alarm@u and (exists v~Item that
                                        v in I[[alarm::incomingBuffer::elements,u]]))
                                            or (warning@u and (exists v~Item that
                                                  v in I[[warning::incomingBuffer::elements,u]]))))
                                                      >>
S [2012] first start;
         then accept AadlEvent via alarm;
         then done;
Q [1992] << true >>
```

Reduced in `ASW_1` (its obligations derived from `Alert_Sequence_Watcher.i::hear_alarm`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::hear_warning

Alert_Sequence_Watcher.i: <<M(watching) and x>> A <<M(heard_warning)>> for hear_warning: watching-[x]->heard_warning{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2028] << (warning@now and (exists v~Item that
                                v in I[[warning::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(watching) ., now are
                   not ((alarm@u and (exists v~Item that
                                        v in I[[alarm::incomingBuffer::elements,u]]))
                                            or (warning@u and (exists v~Item that
                                                  v in I[[warning::incomingBuffer::elements,u]]))))
                                                      >>
S [2032] first start;
         then accept AadlEvent via warning;
         then done;
Q [1993] << true >>
```

Reduced in `ASW_1` (its obligations derived from `Alert_Sequence_Watcher.i::hear_warning`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::stop

Alert_Sequence_Watcher.i: <<M(alerted) and x>> A <<M(stopped)>> for stop: alerted-[x]->stopped{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2048] << (stop_button_pressed@now and (exists v~Item that
                                            v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(alerted) ., now are
                   not (stop_button_pressed@u and (exists v~Item that
                         v in I[[stop_button_pressed::incomingBuffer::elements,u]]))) >>
S [2052] first start;
         then accept AadlEvent via stop_button_pressed;
         then done;
Q [1995] << true >>
```

Reduced in `ASW_1` (its obligations derived from `Alert_Sequence_Watcher.i::stop`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::hear_alarm_stopped

Alert_Sequence_Watcher.i: <<M(stopped) and x>> A <<M(stopped_alarm)>> for hear_alarm_stopped: stopped-[x]->stopped_alarm{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [2062] first start;
         then accept AadlEvent via alarm;
         then done;
Q [1996] << true >>
```

Reduced in `ASW_1` (its obligations derived from `Alert_Sequence_Watcher.i::hear_alarm_stopped`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::hear_warning_stopped

Alert_Sequence_Watcher.i: <<M(stopped) and x>> A <<M(stopped_warning)>> for hear_warning_stopped: stopped-[x]->stopped_warning{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [2082] first start;
         then accept AadlEvent via warning;
         then done;
Q [1997] << true >>
```

Reduced in `ASW_1` (its obligations derived from `Alert_Sequence_Watcher.i::hear_warning_stopped`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::start_

Alert_Sequence_Watcher.i: <<M(stopped) and x>> A <<M(ended)>> for start_: stopped-[x]->ended{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [2102] first start;
         then accept AadlEvent via start_button_pressed;
         then done;
Q [1999] << true >>
```

Reduced in `ASW_1` (its obligations derived from `Alert_Sequence_Watcher.i::start_`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::third

Alert_Sequence_Watcher.i: <<M(ended) and x>> A <<M(watching)>> for third: ended-[x]->watching{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2108] << seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0 >>
S [2112] first start;
         then send new AadlEvent() via alert_stop_start {
           @Assert{k=AssertKind::post; f="<< ALERT_STOP_START() >>";} }
         then assign one_before := latest {
           @Assert{k=AssertKind::post; f="<< I[[Alert_Sequence_Watcher::one_before,now]] = "+
             "I[[Alert_Sequence_Watcher::latest,now]] >>";} }
         then assign latest := seconds(localClock.currentTime);
         then done;
Q [1991] << true >>
```

Reduced in `ASW_1` (its obligations derived from `Alert_Sequence_Watcher.i::third`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::fewer

Alert_Sequence_Watcher.i: <<M(ended) and x>> A <<M(watching)>> for fewer: ended-[x]->watching{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2123] << seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) > 600.0 >>
S [2127] first start;
         then assign one_before := latest {
           @Assert{k=AssertKind::post; f="<< I[[Alert_Sequence_Watcher::one_before,now]] = "+
             "I[[Alert_Sequence_Watcher::latest,now]] >>";} }
         then assign latest := seconds(localClock.currentTime);
         then done;
Q [1991] << true >>
```

Reduced in `ASW_1` (its obligations derived from `Alert_Sequence_Watcher.i::fewer`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::start_alerted

Alert_Sequence_Watcher.i: <<M(stopped_alerted) and x>> A <<M(ended_alerted)>> for start_alerted: stopped_alerted-[x]->ended_alerted{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2136] << (start_button_pressed@now and (exists v~Item that
                                             v in
                                           I[[start_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(stopped_alerted) ., now are
                   not (start_button_pressed@u and (exists v~Item that
                         v in I[[start_button_pressed::incomingBuffer::elements,u]]))) >>
S [2140] first start;
         then accept AadlEvent via start_button_pressed;
         then done;
Q [2000] << true >>
```

Reduced in `ASW_1` (its obligations derived from `Alert_Sequence_Watcher.i::start_alerted`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::third_alerted

Alert_Sequence_Watcher.i: <<M(ended_alerted) and x>> A <<M(alerted)>> for third_alerted: ended_alerted-[x]->alerted{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2146] << seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) <= 600.0 >>
S [2150] first start;
         then send new AadlEvent() via alert_stop_start {
           @Assert{k=AssertKind::post; f="<< ALERT_STOP_START() >>";} }
         then assign one_before := latest {
           @Assert{k=AssertKind::post; f="<< I[[Alert_Sequence_Watcher::one_before,now]] = "+
             "I[[Alert_Sequence_Watcher::latest,now]] >>";} }
         then assign latest := seconds(localClock.currentTime);
         then done;
Q [1994] << true >>
```

Reduced in `ASW_1` (its obligations derived from `Alert_Sequence_Watcher.i::third_alerted`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alert_Sequence_Watcher.i::fewer_alerted

Alert_Sequence_Watcher.i: <<M(ended_alerted) and x>> A <<M(alerted)>> for fewer_alerted: ended_alerted-[x]->alerted{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2161] << seconds(now) - realOf(I[[Alert_Sequence_Watcher::one_before,now]]) > 600.0 >>
S [2165] first start;
         then assign one_before := latest {
           @Assert{k=AssertKind::post; f="<< I[[Alert_Sequence_Watcher::one_before,now]] = "+
             "I[[Alert_Sequence_Watcher::latest,now]] >>";} }
         then assign latest := seconds(localClock.currentTime);
         then done;
Q [1994] << true >>
```

Reduced in `ASW_1` (its obligations derived from `Alert_Sequence_Watcher.i::fewer_alerted`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASW_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end ASW_0.Alert_Sequence_Watcher.i
