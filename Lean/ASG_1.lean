import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# ASG_1:  ASG_0.po with successions reduced

Generated from `ASG_1.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace ASG_1.Alarm_Signal_Thread.i

/-- Alarm_Signal_Thread.i: Serban's Theorem:  disjunction of execute conditions leaving state chosen, <<M(chosen)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1631] << true >>
S [1631] ->
Q [1748] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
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
P [1633] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>
S [1632] ->
Q [1867] << (I[[Alarm_Signal_Thread::by_network,now]] = true)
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
P [1637] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
S [1636] ->
Q [1902] << (I[[Alarm_Signal_Thread::by_network,now]] = true)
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

/-! ### Alarm_Signal_Thread.i::go.1

Alarm_Signal_Thread.i: <<P>> S1 <<Q1>> in sequential composition for go

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::go
By: reduce succession
P [1642] << true >>
S [1646] assign choice := iPCA_Types::AlarmInactivation::On
Q [1647] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::go.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::go.2

Alarm_Signal_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for go

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::go
By: reduce succession
P [1647] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
S [1649] assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On
Q [1650] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::go.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::go.3

Alarm_Signal_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for go

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::go
By: reduce succession
P [1650] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>
S [1653] send alarm_signals.itm via alarm_signals
Q [1622] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::go.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::cp_sounding.1

Alarm_Signal_Thread.i: <<P>> S1 <<Q1>> in sequential composition for cp_sounding

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::cp_sounding
By: reduce succession
P [1622] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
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
S [1663] accept AadlEvent via cp_inactivation
Q [1664] << cp_inactivation@now >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::cp_sounding.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::cp_sounding.2

Alarm_Signal_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for cp_sounding

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::cp_sounding
By: reduce succession
P [1664] << cp_inactivation@now >>
S [1665] assign choice := cp_inactivation.itm.value
Q [1666] << I[[Alarm_Signal_Thread::choice,now]] = I[[cp_inactivation::itm::value,now]] >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::cp_sounding.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::cp_sounding.3

Alarm_Signal_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for cp_sounding

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::cp_sounding
By: reduce succession
P [1666] << I[[Alarm_Signal_Thread::choice,now]] = I[[cp_inactivation::itm::value,now]] >>
S [1668] assign by_network := false
Q [1631] << true >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::cp_sounding.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::net_sounding.1

Alarm_Signal_Thread.i: <<P>> S1 <<Q1>> in sequential composition for net_sounding

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::net_sounding
By: reduce succession
P [1622] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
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
S [1678] accept AadlEvent via network_inactivation
Q [1679] << network_inactivation@now >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::net_sounding.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::net_sounding.2

Alarm_Signal_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for net_sounding

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::net_sounding
By: reduce succession
P [1679] << network_inactivation@now >>
S [1680] assign choice := network_inactivation.itm.value
Q [1681] << I[[Alarm_Signal_Thread::choice,now]] = I[[network_inactivation::itm::value,now]] >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::net_sounding.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::net_sounding.3

Alarm_Signal_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for net_sounding

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::net_sounding
By: reduce succession
P [1681] << I[[Alarm_Signal_Thread::choice,now]] = I[[network_inactivation::itm::value,now]] >>
S [1683] assign by_network := true
Q [1631] << true >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::net_sounding.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::cp_paused.1

Alarm_Signal_Thread.i: <<P>> S1 <<Q1>> in sequential composition for cp_paused

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::cp_paused
By: reduce succession
P [1625] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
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
S [1693] accept AadlEvent via cp_inactivation
Q [1694] << cp_inactivation@now >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::cp_paused.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::cp_paused.2

Alarm_Signal_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for cp_paused

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::cp_paused
By: reduce succession
P [1694] << cp_inactivation@now >>
S [1695] assign choice := cp_inactivation.itm.value
Q [1696] << I[[Alarm_Signal_Thread::choice,now]] = I[[cp_inactivation::itm::value,now]] >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::cp_paused.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::cp_paused.3

Alarm_Signal_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for cp_paused

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::cp_paused
By: reduce succession
P [1696] << I[[Alarm_Signal_Thread::choice,now]] = I[[cp_inactivation::itm::value,now]] >>
S [1698] assign by_network := false
Q [1631] << true >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::cp_paused.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::net_paused.1

Alarm_Signal_Thread.i: <<P>> S1 <<Q1>> in sequential composition for net_paused

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::net_paused
By: reduce succession
P [1625] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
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
S [1708] accept AadlEvent via network_inactivation
Q [1709] << network_inactivation@now >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::net_paused.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::net_paused.2

Alarm_Signal_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for net_paused

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::net_paused
By: reduce succession
P [1709] << network_inactivation@now >>
S [1710] assign choice := network_inactivation.itm.value
Q [1711] << I[[Alarm_Signal_Thread::choice,now]] = I[[network_inactivation::itm::value,now]] >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::net_paused.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::net_paused.3

Alarm_Signal_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for net_paused

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::net_paused
By: reduce succession
P [1711] << I[[Alarm_Signal_Thread::choice,now]] = I[[network_inactivation::itm::value,now]] >>
S [1713] assign by_network := true
Q [1631] << true >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::net_paused.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::cp_silenced.1

Alarm_Signal_Thread.i: <<P>> S1 <<Q1>> in sequential composition for cp_silenced

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::cp_silenced
By: reduce succession
P [1629] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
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
S [1723] accept AadlEvent via cp_inactivation
Q [1724] << cp_inactivation@now >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::cp_silenced.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::cp_silenced.2

Alarm_Signal_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for cp_silenced

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::cp_silenced
By: reduce succession
P [1724] << cp_inactivation@now >>
S [1725] assign choice := cp_inactivation.itm.value
Q [1726] << I[[Alarm_Signal_Thread::choice,now]] = I[[cp_inactivation::itm::value,now]] >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::cp_silenced.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::cp_silenced.3

Alarm_Signal_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for cp_silenced

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::cp_silenced
By: reduce succession
P [1726] << I[[Alarm_Signal_Thread::choice,now]] = I[[cp_inactivation::itm::value,now]] >>
S [1728] assign by_network := false
Q [1631] << true >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::cp_silenced.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::net_silenced.1

Alarm_Signal_Thread.i: <<P>> S1 <<Q1>> in sequential composition for net_silenced

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::net_silenced
By: reduce succession
P [1629] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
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
S [1738] accept AadlEvent via network_inactivation
Q [1739] << network_inactivation@now >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::net_silenced.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::net_silenced.2

Alarm_Signal_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for net_silenced

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::net_silenced
By: reduce succession
P [1739] << network_inactivation@now >>
S [1740] assign choice := network_inactivation.itm.value
Q [1741] << I[[Alarm_Signal_Thread::choice,now]] = I[[network_inactivation::itm::value,now]] >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::net_silenced.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::net_silenced.3

Alarm_Signal_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for net_silenced

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::net_silenced
By: reduce succession
P [1741] << I[[Alarm_Signal_Thread::choice,now]] = I[[network_inactivation::itm::value,now]] >>
S [1743] assign by_network := true
Q [1631] << true >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::net_silenced.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::turn_on.1

Alarm_Signal_Thread.i: <<P1>> S1 <<Q1>> in sequential composition for turn_on

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::turn_on
By: reduce succession
P [1754] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
S [1753] assign alarm_signals.itm.value := choice
Q [1756] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::turn_on.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::turn_on.2

Alarm_Signal_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for turn_on

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::turn_on
By: reduce succession
P [1756] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
S [1758] send alarm_signals.itm via alarm_signals
Q [1622] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::turn_on.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Signal_Thread.i: <<P>> -> <<P1>> in sequential composition for pause

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::pause
By: reduce succession
P [1763] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused)
                or (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused) >>
S [1769] ->
Q [1770] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>
``` -/
theorem «pause.1» : holds (cond% << pause_1 :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused)
      or (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused))
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
      or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)) >>) := by
  simp only [holds, id]; intros; rename_i hP
  exact hP

/-! ### Alarm_Signal_Thread.i::pause.2

Alarm_Signal_Thread.i: <<P1>> S1 <<Q1>> in sequential composition for pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::pause
By: reduce succession
P [1770] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>
S [1769] assign alarm_signals.itm.value := choice
Q [1773] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::pause.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::pause.3

Alarm_Signal_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for pause

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::pause
By: reduce succession
P [1773] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>
S [1776] send alarm_signals.itm via alarm_signals
Q [1625] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::pause.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Signal_Thread.i: <<P>> -> <<P1>> in sequential composition for turn_off

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::turn_off
By: reduce succession
P [1781] << ((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
                and (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused)))
                and (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused))
                >>
S [1788] ->
Q [1789] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
``` -/
theorem «turn_off.1» : holds (cond% << turn_off_1 :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
      and (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused)))
      and (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)))
    implies
    (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1.1

/-! ### Alarm_Signal_Thread.i::turn_off.2

Alarm_Signal_Thread.i: <<P1>> S1 <<Q1>> in sequential composition for turn_off

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::turn_off
By: reduce succession
P [1789] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
S [1788] assign alarm_signals.itm.value := choice
Q [1791] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::turn_off.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::turn_off.3

Alarm_Signal_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for turn_off

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::turn_off
By: reduce succession
P [1791] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
S [1793] send alarm_signals.itm via alarm_signals
Q [1629] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::turn_off.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::pause_ends.1

Alarm_Signal_Thread.i: <<P>> S1 <<Q1>> in sequential composition for pause_ends

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::pause_ends
By: reduce succession
P [1625] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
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
S [1803] assign choice := iPCA_Types::AlarmInactivation::On
Q [1804] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::pause_ends.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::pause_ends.2

Alarm_Signal_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for pause_ends

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::pause_ends
By: reduce succession
P [1804] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
S [1806] assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On
Q [1807] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::pause_ends.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::pause_ends.3

Alarm_Signal_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for pause_ends

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::pause_ends
By: reduce succession
P [1807] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>
S [1810] send alarm_signals.itm via alarm_signals
Q [1622] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::pause_ends.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::stop_paused.1

Alarm_Signal_Thread.i: <<P>> S1 <<Q1>> in sequential composition for stop_paused

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::stop_paused
By: reduce succession
P [1625] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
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
S [1820] accept AadlEvent via stop_button_pressed
Q [1821] << stop_button_pressed@now >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::stop_paused.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::stop_paused.2

Alarm_Signal_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for stop_paused

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::stop_paused
By: reduce succession
P [1821] << stop_button_pressed@now >>
S [1822] assign choice := iPCA_Types::AlarmInactivation::On
Q [1823] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::stop_paused.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::stop_paused.3

Alarm_Signal_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for stop_paused

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::stop_paused
By: reduce succession
P [1823] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
S [1825] assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On
Q [1826] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::stop_paused.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::stop_paused.4

Alarm_Signal_Thread.i: <<Q3>> S4 <<Q>> in sequential composition for stop_paused

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::stop_paused
By: reduce succession
P [1826] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>
S [1829] send alarm_signals.itm via alarm_signals
Q [1622] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::stop_paused.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::stop_silenced.1

Alarm_Signal_Thread.i: <<P>> S1 <<Q1>> in sequential composition for stop_silenced

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::stop_silenced
By: reduce succession
P [1629] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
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
S [1839] accept AadlEvent via stop_button_pressed
Q [1840] << stop_button_pressed@now >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::stop_silenced.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::stop_silenced.2

Alarm_Signal_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for stop_silenced

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::stop_silenced
By: reduce succession
P [1840] << stop_button_pressed@now >>
S [1841] assign choice := iPCA_Types::AlarmInactivation::On
Q [1842] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::stop_silenced.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::stop_silenced.3

Alarm_Signal_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for stop_silenced

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::stop_silenced
By: reduce succession
P [1842] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
S [1844] assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On
Q [1845] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::stop_silenced.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::stop_silenced.4

Alarm_Signal_Thread.i: <<Q3>> S4 <<Q>> in sequential composition for stop_silenced

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::stop_silenced
By: reduce succession
P [1845] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>
S [1848] send alarm_signals.itm via alarm_signals
Q [1622] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::stop_silenced.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::network_lost_paused.1

Alarm_Signal_Thread.i: <<P>> S1 <<Q1>> in sequential composition for network_lost_paused

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::network_lost_paused
By: reduce succession
P [1625] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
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
S [1858] accept AadlEvent via network_lost
Q [1859] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
                and network_lost@now >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::network_lost_paused.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Signal_Thread.i: <<Q1>> -> <<Q>> in sequential composition for network_lost_paused

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::network_lost_paused
By: reduce succession
P [1859] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
                and network_lost@now >>
S [1863] ->
Q [1633] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>
``` -/
theorem «network_lost_paused.2» : holds (cond% << network_lost_paused_2 : network_lost~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
      or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused) and network_lost@now)
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
      or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1

/-! ### Alarm_Signal_Thread.i::reactivate_paused.1

Alarm_Signal_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reactivate_paused

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::reactivate_paused
By: reduce succession
P [1633] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
            and (I[[Alarm_Signal_Thread::by_network,now]] = true) >>
S [1872] assign choice := iPCA_Types::AlarmInactivation::On
Q [1873] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::reactivate_paused.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::reactivate_paused.2

Alarm_Signal_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for reactivate_paused

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::reactivate_paused
By: reduce succession
P [1873] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
S [1875] assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On
Q [1876] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::reactivate_paused.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::reactivate_paused.3

Alarm_Signal_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for reactivate_paused

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::reactivate_paused
By: reduce succession
P [1876] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>
S [1879] send alarm_signals.itm via alarm_signals
Q [1622] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::reactivate_paused.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Signal_Thread.i: <<M(lost_paused) and x>> -> <<M(paused)>> for keep_paused: lost_paused-[x]->paused{}

`P implies Q` at every instant `now`.

```
P [1633] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
            and (not (I[[Alarm_Signal_Thread::by_network,now]] = true)) >>
S [1884] ->
Q [1625] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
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

/-! ### Alarm_Signal_Thread.i::network_lost_silenced.1

Alarm_Signal_Thread.i: <<P>> S1 <<Q1>> in sequential composition for network_lost_silenced

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::network_lost_silenced
By: reduce succession
P [1629] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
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
S [1894] accept AadlEvent via network_lost
Q [1895] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
                and network_lost@now >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::network_lost_silenced.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Signal_Thread.i: <<Q1>> -> <<Q>> in sequential composition for network_lost_silenced

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::network_lost_silenced
By: reduce succession
P [1895] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
                and network_lost@now >>
S [1898] ->
Q [1637] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
``` -/
theorem «network_lost_silenced.2» : holds (cond% << network_lost_silenced_2 : network_lost~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)) and network_lost@now)
    implies
    (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1

/-! ### Alarm_Signal_Thread.i::reactivate_silenced.1

Alarm_Signal_Thread.i: <<P>> S1 <<Q1>> in sequential composition for reactivate_silenced

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::reactivate_silenced
By: reduce succession
P [1637] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
            and (I[[Alarm_Signal_Thread::by_network,now]] = true) >>
S [1907] assign choice := iPCA_Types::AlarmInactivation::On
Q [1908] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::reactivate_silenced.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::reactivate_silenced.2

Alarm_Signal_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for reactivate_silenced

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::reactivate_silenced
By: reduce succession
P [1908] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
S [1910] assign alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On
Q [1911] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::reactivate_silenced.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Alarm_Signal_Thread.i::reactivate_silenced.3

Alarm_Signal_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for reactivate_silenced

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Alarm_Signal_Thread.i::reactivate_silenced
By: reduce succession
P [1911] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On >>
S [1914] send alarm_signals.itm via alarm_signals
Q [1622] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
```

Reduced in `ASG_2` (its obligations derived from `Alarm_Signal_Thread.i::reactivate_silenced.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `ASG_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Alarm_Signal_Thread.i: <<M(lost_silenced) and x>> -> <<M(silenced)>> for keep_silenced: lost_silenced-[x]->silenced{}

`P implies Q` at every instant `now`.

```
P [1637] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
            and (not (I[[Alarm_Signal_Thread::by_network,now]] = true)) >>
S [1919] ->
Q [1629] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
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

end ASG_1.Alarm_Signal_Thread.i
