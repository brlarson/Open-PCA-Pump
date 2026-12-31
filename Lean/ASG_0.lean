import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# ASG_0:  verification conditions of ../iPCA_Operation_Threads.sysml, ../BLESS_Types.sysml, ../Physical_Types.sysml, ../Platform/Abstract_Devices.sysml, ../Platform/Buses.sysml, ../Platform/CPAL.sysml, ../Platform/Communications.sysml, ../Platform/Device_Drivers.sysml, ../Platform/Feature_Groups.sysml, ../Platform/Functional.sysml, ../Platform/Hardware.sysml, ../Platform/Human_Machine_Interface.sysml, ../Platform/Logging.sysml, ../Platform/Operation.sysml, ../Platform/Peripherals.sysml, ../Platform/Platform.sysml, ../Platform/Platform_Properties.sysml, ../Platform/Safety.sysml, ../Platform/Security.sysml, ../Platform/Separation.sysml, ../Platform/Services.sysml, ../Platform/Storage_Services.sysml, ../iPCA_Assertions.sysml, ../iPCA_Boss.sysml, ../iPCA_Buses.sysml, ../iPCA_Communication.sysml, ../iPCA_Context.sysml, ../iPCA_Control_Panel.sysml, ../iPCA_Drug_Library.sysml, ../iPCA_Feature_Groups.sysml, ../iPCA_HMI.sysml, ../iPCA_Hardware.sysml, ../iPCA_Hazard_Sets.sysml, ../iPCA_Medical_Device.sysml, ../iPCA_Operation.sysml, ../iPCA_Peripherals.sysml, ../iPCA_Power.sysml, ../iPCA_Properties.sysml, ../iPCA_Safety.sysml, ../iPCA_Security.sysml, ../iPCA_Services.sysml, ../iPCA_Types.sysml

Generated from `ASG_0.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace ASG_0.Alarm_Signal_Thread.i

/-- Alarm_Signal_Thread.i: Serban's Theorem:  disjunction of execute conditions leaving state chosen, <<M(chosen)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1662] << true >>
S [1662] ->
Q [1779] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
            or ((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused)
                or (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused))
            or (((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
                and (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused)))
                and (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)))
                >>
``` -/
theorem chosen_serban : holds (cond% << chosen_serban :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
      or ((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused)
      or (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused))
      or (((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
      and (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused)))
      and (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)))) >>) := by
  simp only [holds, id]; intros
  -- on, one of the pauses, or neither
  have key : ∀ a b c : Prop, a ∨ (b ∨ c) ∨ ((¬ a ∧ ¬ b) ∧ ¬ c) := by intro a b c; tauto
  exact key _ _ _

/-- Alarm_Signal_Thread.i: Serban's Theorem:  disjunction of execute conditions leaving state lost_paused, <<M(lost_paused)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1664] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>
S [1663] ->
Q [1898] << (I[[Alarm_Signal_Thread::by_network,now]] = true)
            or (not (I[[Alarm_Signal_Thread::by_network,now]] = true)) >>
``` -/
theorem lost_paused_serban : holds (cond% << lost_paused_serban :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
      or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
    implies
    ((I[[Alarm_Signal_Thread::by_network,now]] = true) or (not (I[[Alarm_Signal_Thread::by_network,now]] = true)))) >>) := by
  simp only [holds, id]; intros
  exact Classical.em _

/-- Alarm_Signal_Thread.i: Serban's Theorem:  disjunction of execute conditions leaving state lost_silenced, <<M(lost_silenced)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1668] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
S [1667] ->
Q [1933] << (I[[Alarm_Signal_Thread::by_network,now]] = true)
            or (not (I[[Alarm_Signal_Thread::by_network,now]] = true)) >>
``` -/
theorem lost_silenced_serban : holds (cond% << lost_silenced_serban :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
    implies
    ((I[[Alarm_Signal_Thread::by_network,now]] = true) or (not (I[[Alarm_Signal_Thread::by_network,now]] = true)))) >>) := by
  simp only [holds, id]; intros
  exact Classical.em _

/-! ### Alarm_Signal_Thread.i::go

Alarm_Signal_Thread.i: <<M(powerOn) and x>> A <<M(sounding)>> for go: powerOn-[x]->sounding{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1673] << true >>
S [1676] first start;
         then assign choice := iPCA_Types::AlarmInactivation::On {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::On >>";} }
         then assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::On and "+
             "I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>";} }
         then send alarm_signals.itm via alarm_signals;
         then done;
Q [1653] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_1` (its obligations derived from `Alarm_Signal_Thread.i::go`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::cp_sounding

Alarm_Signal_Thread.i: <<M(sounding) and x>> A <<M(chosen)>> for cp_sounding: sounding-[x]->chosen{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1653] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
            and (cp_inactivation@now and (exists v~Item that
                                            v in
                                                I[[cp_inactivation::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(sounding) ., now are
                   not ((cp_inactivation@u and (exists v~Item that
                                                  v in
                                                  I[[cp_inactivation::incomingBuffer::elements,u]]))
                                                      or
                                                      (network_inactivation@u
                                                      and (exists v~Item that
                                                            v in
                                           I[[network_inactivation::incomingBuffer::elements,u]]))))
                                                                >>
S [1693] first start;
         then accept AadlEvent via cp_inactivation {
           @Assert{k=AssertKind::post; f="<< cp_inactivation@now >>";} }
         then assign choice := cp_inactivation.itm.value {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "I[[cp_inactivation::itm::value,now]] >>";} }
         then assign by_network := false;
         then done;
Q [1662] << true >>
```

Reduced in `ASG_1` (its obligations derived from `Alarm_Signal_Thread.i::cp_sounding`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::net_sounding

Alarm_Signal_Thread.i: <<M(sounding) and x>> A <<M(chosen)>> for net_sounding: sounding-[x]->chosen{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1653] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
            and (network_inactivation@now and (exists v~Item that
                                                 v in
                                           I[[network_inactivation::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(sounding) ., now are
                   not ((cp_inactivation@u and (exists v~Item that
                                                  v in
                                                  I[[cp_inactivation::incomingBuffer::elements,u]]))
                                                      or
                                                      (network_inactivation@u
                                                      and (exists v~Item that
                                                            v in
                                           I[[network_inactivation::incomingBuffer::elements,u]]))))
                                                                >>
S [1708] first start;
         then accept AadlEvent via network_inactivation {
           @Assert{k=AssertKind::post; f="<< network_inactivation@now >>";} }
         then assign choice := network_inactivation.itm.value {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "I[[network_inactivation::itm::value,now]] >>";} }
         then assign by_network := true;
         then done;
Q [1662] << true >>
```

Reduced in `ASG_1` (its obligations derived from `Alarm_Signal_Thread.i::net_sounding`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::cp_paused

Alarm_Signal_Thread.i: <<M(paused) and x>> A <<M(chosen)>> for cp_paused: paused-[x]->chosen{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1656] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
            and (cp_inactivation@now and (exists v~Item that
                                            v in
                                                I[[cp_inactivation::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(paused) ., now are
                   not ((cp_inactivation@u and (exists v~Item that
                                                  v in
                                                  I[[cp_inactivation::incomingBuffer::elements,u]]))
                                                      or
                                                      (network_inactivation@u
                                                      and (exists v~Item that
                                                            v in
                                             I[[network_inactivation::incomingBuffer::elements,u]]))
                                                                or TimedOut({alarm_signals},600.0,u)
                                                                or
                                                                (stop_button_pressed@u
                                                                and (exists v~Item that
                                                                      v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (network_lost@u
                                                                          and (exists v~Item that
                                                                                v in
                                                   I[[network_lost::incomingBuffer::elements,u]]))))
                                                                                    >>
S [1723] first start;
         then accept AadlEvent via cp_inactivation {
           @Assert{k=AssertKind::post; f="<< cp_inactivation@now >>";} }
         then assign choice := cp_inactivation.itm.value {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "I[[cp_inactivation::itm::value,now]] >>";} }
         then assign by_network := false;
         then done;
Q [1662] << true >>
```

Reduced in `ASG_1` (its obligations derived from `Alarm_Signal_Thread.i::cp_paused`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::net_paused

Alarm_Signal_Thread.i: <<M(paused) and x>> A <<M(chosen)>> for net_paused: paused-[x]->chosen{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1656] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
            and (network_inactivation@now and (exists v~Item that
                                                 v in
                                           I[[network_inactivation::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(paused) ., now are
                   not ((cp_inactivation@u and (exists v~Item that
                                                  v in
                                                  I[[cp_inactivation::incomingBuffer::elements,u]]))
                                                      or
                                                      (network_inactivation@u
                                                      and (exists v~Item that
                                                            v in
                                             I[[network_inactivation::incomingBuffer::elements,u]]))
                                                                or TimedOut({alarm_signals},600.0,u)
                                                                or
                                                                (stop_button_pressed@u
                                                                and (exists v~Item that
                                                                      v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (network_lost@u
                                                                          and (exists v~Item that
                                                                                v in
                                                   I[[network_lost::incomingBuffer::elements,u]]))))
                                                                                    >>
S [1738] first start;
         then accept AadlEvent via network_inactivation {
           @Assert{k=AssertKind::post; f="<< network_inactivation@now >>";} }
         then assign choice := network_inactivation.itm.value {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "I[[network_inactivation::itm::value,now]] >>";} }
         then assign by_network := true;
         then done;
Q [1662] << true >>
```

Reduced in `ASG_1` (its obligations derived from `Alarm_Signal_Thread.i::net_paused`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::cp_silenced

Alarm_Signal_Thread.i: <<M(silenced) and x>> A <<M(chosen)>> for cp_silenced: silenced-[x]->chosen{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1660] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
            and (cp_inactivation@now and (exists v~Item that
                                            v in
                                                I[[cp_inactivation::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(silenced) ., now are
                   not ((cp_inactivation@u and (exists v~Item that
                                                  v in
                                                  I[[cp_inactivation::incomingBuffer::elements,u]]))
                                                      or
                                                      (network_inactivation@u
                                                      and (exists v~Item that
                                                            v in
                                             I[[network_inactivation::incomingBuffer::elements,u]]))
                                                                or
                                                                (stop_button_pressed@u
                                                                and (exists v~Item that
                                                                      v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (network_lost@u
                                                                          and (exists v~Item that
                                                                                v in
                                                   I[[network_lost::incomingBuffer::elements,u]]))))
                                                                                    >>
S [1753] first start;
         then accept AadlEvent via cp_inactivation {
           @Assert{k=AssertKind::post; f="<< cp_inactivation@now >>";} }
         then assign choice := cp_inactivation.itm.value {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "I[[cp_inactivation::itm::value,now]] >>";} }
         then assign by_network := false;
         then done;
Q [1662] << true >>
```

Reduced in `ASG_1` (its obligations derived from `Alarm_Signal_Thread.i::cp_silenced`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::net_silenced

Alarm_Signal_Thread.i: <<M(silenced) and x>> A <<M(chosen)>> for net_silenced: silenced-[x]->chosen{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1660] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
            and (network_inactivation@now and (exists v~Item that
                                                 v in
                                           I[[network_inactivation::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(silenced) ., now are
                   not ((cp_inactivation@u and (exists v~Item that
                                                  v in
                                                  I[[cp_inactivation::incomingBuffer::elements,u]]))
                                                      or
                                                      (network_inactivation@u
                                                      and (exists v~Item that
                                                            v in
                                             I[[network_inactivation::incomingBuffer::elements,u]]))
                                                                or
                                                                (stop_button_pressed@u
                                                                and (exists v~Item that
                                                                      v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (network_lost@u
                                                                          and (exists v~Item that
                                                                                v in
                                                   I[[network_lost::incomingBuffer::elements,u]]))))
                                                                                    >>
S [1768] first start;
         then accept AadlEvent via network_inactivation {
           @Assert{k=AssertKind::post; f="<< network_inactivation@now >>";} }
         then assign choice := network_inactivation.itm.value {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "I[[network_inactivation::itm::value,now]] >>";} }
         then assign by_network := true;
         then done;
Q [1662] << true >>
```

Reduced in `ASG_1` (its obligations derived from `Alarm_Signal_Thread.i::net_silenced`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::turn_on

Alarm_Signal_Thread.i: <<M(chosen) and x>> A <<M(sounding)>> for turn_on: chosen-[x]->sounding{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1779] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
S [1783] first start;
         then assign alarm_signals.itm.value := choice {
           @Assert{k=AssertKind::pre; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::On >>";}
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::On >>";} }
         then send alarm_signals.itm via alarm_signals;
         then done;
Q [1653] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_1` (its obligations derived from `Alarm_Signal_Thread.i::turn_on`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::pause

Alarm_Signal_Thread.i: <<M(chosen) and x>> A <<M(paused)>> for pause: chosen-[x]->paused{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1794] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused)
                or (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused) >>
S [1799] first start;
         then assign alarm_signals.itm.value := choice {
           @Assert{k=AssertKind::pre; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::Alarm_Paused or "+
             "I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>";}
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::Alarm_Paused or "+
             "I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>";} }
         then send alarm_signals.itm via alarm_signals;
         then done;
Q [1656] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>
```

Reduced in `ASG_1` (its obligations derived from `Alarm_Signal_Thread.i::pause`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::turn_off

Alarm_Signal_Thread.i: <<M(chosen) and x>> A <<M(silenced)>> for turn_off: chosen-[x]->silenced{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1812] << ((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
                and (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused)))
                and (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused))
                >>
S [1818] first start;
         then assign alarm_signals.itm.value := choice {
           @Assert{k=AssertKind::pre; f="<< not (I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::On) >>";}
           @Assert{k=AssertKind::post; f="<< not (I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::On) >>";} }
         then send alarm_signals.itm via alarm_signals;
         then done;
Q [1660] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
```

Reduced in `ASG_1` (its obligations derived from `Alarm_Signal_Thread.i::turn_off`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::pause_ends

Alarm_Signal_Thread.i: <<M(paused) and x>> A <<M(sounding)>> for pause_ends: paused-[x]->sounding{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1656] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
            and TimedOut({alarm_signals},600.0,now)
            and (forall u~Instant in birth(paused) ., now are
                   not ((cp_inactivation@u and (exists v~Item that
                                                  v in
                                                  I[[cp_inactivation::incomingBuffer::elements,u]]))
                                                      or
                                                      (network_inactivation@u
                                                      and (exists v~Item that
                                                            v in
                                             I[[network_inactivation::incomingBuffer::elements,u]]))
                                                                or TimedOut({alarm_signals},600.0,u)
                                                                or
                                                                (stop_button_pressed@u
                                                                and (exists v~Item that
                                                                      v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (network_lost@u
                                                                          and (exists v~Item that
                                                                                v in
                                                   I[[network_lost::incomingBuffer::elements,u]]))))
                                                                                    >>
S [1833] first start;
         then assign choice := iPCA_Types::AlarmInactivation::On {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::On >>";} }
         then assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::On and "+
             "I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>";} }
         then send alarm_signals.itm via alarm_signals;
         then done;
Q [1653] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_1` (its obligations derived from `Alarm_Signal_Thread.i::pause_ends`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::stop_paused

Alarm_Signal_Thread.i: <<M(paused) and x>> A <<M(sounding)>> for stop_paused: paused-[x]->sounding{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1656] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
            and (stop_button_pressed@now and (exists v~Item that
                                                v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(paused) ., now are
                   not ((cp_inactivation@u and (exists v~Item that
                                                  v in
                                                  I[[cp_inactivation::incomingBuffer::elements,u]]))
                                                      or
                                                      (network_inactivation@u
                                                      and (exists v~Item that
                                                            v in
                                             I[[network_inactivation::incomingBuffer::elements,u]]))
                                                                or TimedOut({alarm_signals},600.0,u)
                                                                or
                                                                (stop_button_pressed@u
                                                                and (exists v~Item that
                                                                      v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (network_lost@u
                                                                          and (exists v~Item that
                                                                                v in
                                                   I[[network_lost::incomingBuffer::elements,u]]))))
                                                                                    >>
S [1850] first start;
         then accept AadlEvent via stop_button_pressed {
           @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
         then assign choice := iPCA_Types::AlarmInactivation::On {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::On >>";} }
         then assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::On and "+
             "I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>";} }
         then send alarm_signals.itm via alarm_signals;
         then done;
Q [1653] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_1` (its obligations derived from `Alarm_Signal_Thread.i::stop_paused`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::stop_silenced

Alarm_Signal_Thread.i: <<M(silenced) and x>> A <<M(sounding)>> for stop_silenced: silenced-[x]->sounding{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1660] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
            and (stop_button_pressed@now and (exists v~Item that
                                                v in
                                            I[[stop_button_pressed::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(silenced) ., now are
                   not ((cp_inactivation@u and (exists v~Item that
                                                  v in
                                                  I[[cp_inactivation::incomingBuffer::elements,u]]))
                                                      or
                                                      (network_inactivation@u
                                                      and (exists v~Item that
                                                            v in
                                             I[[network_inactivation::incomingBuffer::elements,u]]))
                                                                or
                                                                (stop_button_pressed@u
                                                                and (exists v~Item that
                                                                      v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (network_lost@u
                                                                          and (exists v~Item that
                                                                                v in
                                                   I[[network_lost::incomingBuffer::elements,u]]))))
                                                                                    >>
S [1869] first start;
         then accept AadlEvent via stop_button_pressed {
           @Assert{k=AssertKind::post; f="<< stop_button_pressed@now >>";} }
         then assign choice := iPCA_Types::AlarmInactivation::On {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::On >>";} }
         then assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::On and "+
             "I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>";} }
         then send alarm_signals.itm via alarm_signals;
         then done;
Q [1653] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_1` (its obligations derived from `Alarm_Signal_Thread.i::stop_silenced`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::network_lost_paused

Alarm_Signal_Thread.i: <<M(paused) and x>> A <<M(lost_paused)>> for network_lost_paused: paused-[x]->lost_paused{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1656] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
            and (network_lost@now and (exists v~Item that
                                         v in I[[network_lost::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(paused) ., now are
                   not ((cp_inactivation@u and (exists v~Item that
                                                  v in
                                                  I[[cp_inactivation::incomingBuffer::elements,u]]))
                                                      or
                                                      (network_inactivation@u
                                                      and (exists v~Item that
                                                            v in
                                             I[[network_inactivation::incomingBuffer::elements,u]]))
                                                                or TimedOut({alarm_signals},600.0,u)
                                                                or
                                                                (stop_button_pressed@u
                                                                and (exists v~Item that
                                                                      v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (network_lost@u
                                                                          and (exists v~Item that
                                                                                v in
                                                   I[[network_lost::incomingBuffer::elements,u]]))))
                                                                                    >>
S [1888] first start;
         then accept AadlEvent via network_lost {
           @Assert{k=AssertKind::post; f="<< (I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::Alarm_Paused or "+
             "I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused) and "+
             "network_lost@now >>";} }
         then done;
Q [1664] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>
```

Reduced in `ASG_1` (its obligations derived from `Alarm_Signal_Thread.i::network_lost_paused`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::reactivate_paused

Alarm_Signal_Thread.i: <<M(lost_paused) and x>> A <<M(sounding)>> for reactivate_paused: lost_paused-[x]->sounding{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1664] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
            and (I[[Alarm_Signal_Thread::by_network,now]] = true) >>
S [1902] first start;
         then assign choice := iPCA_Types::AlarmInactivation::On {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::On >>";} }
         then assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::On and "+
             "I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>";} }
         then send alarm_signals.itm via alarm_signals;
         then done;
Q [1653] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_1` (its obligations derived from `Alarm_Signal_Thread.i::reactivate_paused`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Signal_Thread.i: <<M(lost_paused) and x>> -> <<M(paused)>> for keep_paused: lost_paused-[x]->paused{}

`P implies Q` at every instant `now`.

```
P [1664] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
            and (not (I[[Alarm_Signal_Thread::by_network,now]] = true)) >>
S [1915] ->
Q [1656] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>
``` -/
theorem keep_paused : holds (cond% << keep_paused :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
      or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
      and (not (I[[Alarm_Signal_Thread::by_network,now]] = true)))
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
      or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1

/-! ### Alarm_Signal_Thread.i::network_lost_silenced

Alarm_Signal_Thread.i: <<M(silenced) and x>> A <<M(lost_silenced)>> for network_lost_silenced: silenced-[x]->lost_silenced{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1660] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
            and (network_lost@now and (exists v~Item that
                                         v in I[[network_lost::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(silenced) ., now are
                   not ((cp_inactivation@u and (exists v~Item that
                                                  v in
                                                  I[[cp_inactivation::incomingBuffer::elements,u]]))
                                                      or
                                                      (network_inactivation@u
                                                      and (exists v~Item that
                                                            v in
                                             I[[network_inactivation::incomingBuffer::elements,u]]))
                                                                or
                                                                (stop_button_pressed@u
                                                                and (exists v~Item that
                                                                      v in
                                              I[[stop_button_pressed::incomingBuffer::elements,u]]))
                                                                          or
                                                                          (network_lost@u
                                                                          and (exists v~Item that
                                                                                v in
                                                   I[[network_lost::incomingBuffer::elements,u]]))))
                                                                                    >>
S [1924] first start;
         then accept AadlEvent via network_lost {
           @Assert{k=AssertKind::post; f="<< (not (I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::On)) and "+
             "network_lost@now >>";} }
         then done;
Q [1668] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
```

Reduced in `ASG_1` (its obligations derived from `Alarm_Signal_Thread.i::network_lost_silenced`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::reactivate_silenced

Alarm_Signal_Thread.i: <<M(lost_silenced) and x>> A <<M(sounding)>> for reactivate_silenced: lost_silenced-[x]->sounding{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [1668] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
            and (I[[Alarm_Signal_Thread::by_network,now]] = true) >>
S [1937] first start;
         then assign choice := iPCA_Types::AlarmInactivation::On {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::On >>";} }
         then assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On {
           @Assert{k=AssertKind::post; f="<< I[[Alarm_Signal_Thread::choice,now]] = "+
             "AlarmInactivation::On and "+
             "I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>";} }
         then send alarm_signals.itm via alarm_signals;
         then done;
Q [1653] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_1` (its obligations derived from `Alarm_Signal_Thread.i::reactivate_silenced`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Signal_Thread.i: <<M(lost_silenced) and x>> -> <<M(silenced)>> for keep_silenced: lost_silenced-[x]->silenced{}

`P implies Q` at every instant `now`.

```
P [1668] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
            and (not (I[[Alarm_Signal_Thread::by_network,now]] = true)) >>
S [1950] ->
Q [1660] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
``` -/
theorem keep_silenced : holds (cond% << keep_silenced :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
      and (not (I[[Alarm_Signal_Thread::by_network,now]] = true)))
    implies
    (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1

end ASG_0.Alarm_Signal_Thread.i
