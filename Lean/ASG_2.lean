import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# ASG_2:  ASG_1.po with atomic actions reduced

Generated from `ASG_2.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace ASG_2.Alarm_Signal_Thread.i

/-- Alarm_Signal_Thread.i: Serban's Theorem:  disjunction of execute conditions leaving state chosen, <<M(chosen)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1661] << true >>
S [1661] ->
Q [1778] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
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
P [1663] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>
S [1662] ->
Q [1897] << (I[[Alarm_Signal_Thread::by_network,now]] = true)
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
P [1667] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
S [1666] ->
Q [1932] << (I[[Alarm_Signal_Thread::by_network,now]] = true)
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

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[choice := iPCA_Types::AlarmInactivation::On]>> for assignment (Assignment, wp) in go.1

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::go.1
By: Assignment
P [1672] << true >>
S [1676] ->
Q [1677] << (AlarmInactivation::On) = AlarmInactivation::On >>
``` -/
theorem «go.1.1» : holds (cond% << go_1_1 :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((AlarmInactivation::On) = AlarmInactivation::On) >>) := by
  simp only [holds, id]; intros; rfl

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On]>> for assignment (Assignment, wp) in go.2

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::go.2
By: Assignment
P [1677] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
S [1679] ->
Q [1680] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and (AlarmInactivation::On) = AlarmInactivation::On >>
``` -/
theorem «go.2.1» : holds (cond% << go_2_1 :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On and (AlarmInactivation::On) = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP, rfl⟩

/-- Alarm_Signal_Thread.i: <<P and alarm_signals@now and Occurs(alarm_signals,now)>> -> <<Q>> for output on event port alarm_signals (SendEventPort) in go.3

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::go.3
By: SendEventPort
P [1680] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On)
            and alarm_signals@now
            and Occurs(alarm_signals,now) >>
S [1683] ->
Q [1652] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
``` -/
theorem «go.3.1» : holds (cond% << go_3_1 : alarm_signals~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
      and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On) and alarm_signals@now
      and Occurs(alarm_signals,now))
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1.1

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q>> for input on port cp_inactivation (Accept) in cp_sounding.1

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::cp_sounding.1
By: Accept
P [1652] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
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
S [1693] ->
Q [1694] << cp_inactivation@now >>
``` -/
theorem «cp_sounding.1.1» : holds (cond% << cp_sounding_1_1 : cp_inactivation,network_inactivation,sounding~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
      and (cp_inactivation@now and (exists v~Item that v in I[[cp_inactivation::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(sounding) ., now are not ((cp_inactivation@u
      and (exists v~Item that v in I[[cp_inactivation::incomingBuffer::elements,u]]))
      or (network_inactivation@u and (exists v~Item that v in I[[network_inactivation::incomingBuffer::elements,u]])))))
    implies
    (cp_inactivation@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.2.1.1

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[choice := cp_inactivation.itm.value]>> for assignment (Assignment, wp) in cp_sounding.2

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::cp_sounding.2
By: Assignment
P [1694] << cp_inactivation@now >>
S [1695] ->
Q [1696] << I[[cp_inactivation::itm::value,now]] = I[[cp_inactivation::itm::value,now]] >>
``` -/
theorem «cp_sounding.2.1» : holds (cond% << cp_sounding_2_1 : cp_inactivation~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((cp_inactivation@now)
    implies
    (I[[cp_inactivation::itm::value,now]] = I[[cp_inactivation::itm::value,now]])) >>) := by
  simp only [holds, id]; intros; rfl

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q>> for input on port network_inactivation (Accept) in net_sounding.1

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::net_sounding.1
By: Accept
P [1652] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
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
S [1708] ->
Q [1709] << network_inactivation@now >>
``` -/
theorem «net_sounding.1.1» :
    holds (cond% << net_sounding_1_1 : cp_inactivation,network_inactivation,sounding~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
      and (network_inactivation@now and (exists v~Item that v in
      I[[network_inactivation::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(sounding) ., now are not ((cp_inactivation@u
      and (exists v~Item that v in I[[cp_inactivation::incomingBuffer::elements,u]]))
      or (network_inactivation@u and (exists v~Item that v in I[[network_inactivation::incomingBuffer::elements,u]])))))
    implies
    (network_inactivation@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.2.1.1

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[choice := network_inactivation.itm.value]>> for assignment (Assignment, wp) in net_sounding.2

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::net_sounding.2
By: Assignment
P [1709] << network_inactivation@now >>
S [1710] ->
Q [1711] << I[[network_inactivation::itm::value,now]] = I[[network_inactivation::itm::value,now]] >>
``` -/
theorem «net_sounding.2.1» : holds (cond% << net_sounding_2_1 : network_inactivation~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((network_inactivation@now)
    implies
    (I[[network_inactivation::itm::value,now]] = I[[network_inactivation::itm::value,now]])) >>) := by
  simp only [holds, id]; intros; rfl

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q>> for input on port cp_inactivation (Accept) in cp_paused.1

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::cp_paused.1
By: Accept
P [1655] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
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
S [1723] ->
Q [1724] << cp_inactivation@now >>
``` -/
theorem «cp_paused.1.1» :
    holds (cond% << cp_paused_1_1 : cp_inactivation,network_inactivation,network_lost,stop_button_pressed,alarm_signals,paused~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
      or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
      and (cp_inactivation@now and (exists v~Item that v in I[[cp_inactivation::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(paused) ., now are not ((cp_inactivation@u
      and (exists v~Item that v in I[[cp_inactivation::incomingBuffer::elements,u]]))
      or (network_inactivation@u and (exists v~Item that v in I[[network_inactivation::incomingBuffer::elements,u]]))
      or TimedOut({alarm_signals},600.0,u) or (stop_button_pressed@u
      and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (network_lost@u and (exists v~Item that v in I[[network_lost::incomingBuffer::elements,u]])))))
    implies
    (cp_inactivation@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.2.1.1

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[choice := cp_inactivation.itm.value]>> for assignment (Assignment, wp) in cp_paused.2

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::cp_paused.2
By: Assignment
P [1724] << cp_inactivation@now >>
S [1725] ->
Q [1726] << I[[cp_inactivation::itm::value,now]] = I[[cp_inactivation::itm::value,now]] >>
``` -/
theorem «cp_paused.2.1» : holds (cond% << cp_paused_2_1 : cp_inactivation~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((cp_inactivation@now)
    implies
    (I[[cp_inactivation::itm::value,now]] = I[[cp_inactivation::itm::value,now]])) >>) := by
  simp only [holds, id]; intros; rfl

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q>> for input on port network_inactivation (Accept) in net_paused.1

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::net_paused.1
By: Accept
P [1655] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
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
S [1738] ->
Q [1739] << network_inactivation@now >>
``` -/
theorem «net_paused.1.1» :
    holds (cond% << net_paused_1_1 : cp_inactivation,network_inactivation,network_lost,stop_button_pressed,alarm_signals,paused~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
      or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
      and (network_inactivation@now and (exists v~Item that v in
      I[[network_inactivation::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(paused) ., now are not ((cp_inactivation@u
      and (exists v~Item that v in I[[cp_inactivation::incomingBuffer::elements,u]]))
      or (network_inactivation@u and (exists v~Item that v in I[[network_inactivation::incomingBuffer::elements,u]]))
      or TimedOut({alarm_signals},600.0,u) or (stop_button_pressed@u
      and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (network_lost@u and (exists v~Item that v in I[[network_lost::incomingBuffer::elements,u]])))))
    implies
    (network_inactivation@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.2.1.1

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[choice := network_inactivation.itm.value]>> for assignment (Assignment, wp) in net_paused.2

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::net_paused.2
By: Assignment
P [1739] << network_inactivation@now >>
S [1740] ->
Q [1741] << I[[network_inactivation::itm::value,now]] = I[[network_inactivation::itm::value,now]] >>
``` -/
theorem «net_paused.2.1» : holds (cond% << net_paused_2_1 : network_inactivation~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((network_inactivation@now)
    implies
    (I[[network_inactivation::itm::value,now]] = I[[network_inactivation::itm::value,now]])) >>) := by
  simp only [holds, id]; intros; rfl

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q>> for input on port cp_inactivation (Accept) in cp_silenced.1

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::cp_silenced.1
By: Accept
P [1659] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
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
S [1753] ->
Q [1754] << cp_inactivation@now >>
``` -/
theorem «cp_silenced.1.1» :
    holds (cond% << cp_silenced_1_1 : cp_inactivation,network_inactivation,network_lost,stop_button_pressed,silenced~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
      and (cp_inactivation@now and (exists v~Item that v in I[[cp_inactivation::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(silenced) ., now are not ((cp_inactivation@u
      and (exists v~Item that v in I[[cp_inactivation::incomingBuffer::elements,u]]))
      or (network_inactivation@u and (exists v~Item that v in I[[network_inactivation::incomingBuffer::elements,u]]))
      or (stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (network_lost@u and (exists v~Item that v in I[[network_lost::incomingBuffer::elements,u]])))))
    implies
    (cp_inactivation@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.2.1.1

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[choice := cp_inactivation.itm.value]>> for assignment (Assignment, wp) in cp_silenced.2

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::cp_silenced.2
By: Assignment
P [1754] << cp_inactivation@now >>
S [1755] ->
Q [1756] << I[[cp_inactivation::itm::value,now]] = I[[cp_inactivation::itm::value,now]] >>
``` -/
theorem «cp_silenced.2.1» : holds (cond% << cp_silenced_2_1 : cp_inactivation~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((cp_inactivation@now)
    implies
    (I[[cp_inactivation::itm::value,now]] = I[[cp_inactivation::itm::value,now]])) >>) := by
  simp only [holds, id]; intros; rfl

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q>> for input on port network_inactivation (Accept) in net_silenced.1

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::net_silenced.1
By: Accept
P [1659] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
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
S [1768] ->
Q [1769] << network_inactivation@now >>
``` -/
theorem «net_silenced.1.1» :
    holds (cond% << net_silenced_1_1 : cp_inactivation,network_inactivation,network_lost,stop_button_pressed,silenced~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
      and (network_inactivation@now and (exists v~Item that v in
      I[[network_inactivation::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(silenced) ., now are not ((cp_inactivation@u
      and (exists v~Item that v in I[[cp_inactivation::incomingBuffer::elements,u]]))
      or (network_inactivation@u and (exists v~Item that v in I[[network_inactivation::incomingBuffer::elements,u]]))
      or (stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (network_lost@u and (exists v~Item that v in I[[network_lost::incomingBuffer::elements,u]])))))
    implies
    (network_inactivation@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.2.1.1

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[choice := network_inactivation.itm.value]>> for assignment (Assignment, wp) in net_silenced.2

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::net_silenced.2
By: Assignment
P [1769] << network_inactivation@now >>
S [1770] ->
Q [1771] << I[[network_inactivation::itm::value,now]] = I[[network_inactivation::itm::value,now]] >>
``` -/
theorem «net_silenced.2.1» : holds (cond% << net_silenced_2_1 : network_inactivation~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((network_inactivation@now)
    implies
    (I[[network_inactivation::itm::value,now]] = I[[network_inactivation::itm::value,now]])) >>) := by
  simp only [holds, id]; intros; rfl

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[alarm_signals.itm.value := choice]>> for assignment (Assignment, wp) in turn_on.1

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::turn_on.1
By: Assignment
P [1784] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
S [1783] ->
Q [1786] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
``` -/
theorem «turn_on.1.1» : holds (cond% << turn_on_1_1 :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP

/-- Alarm_Signal_Thread.i: <<P and alarm_signals@now and Occurs(alarm_signals,now)>> -> <<Q>> for output on event port alarm_signals (SendEventPort) in turn_on.2

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::turn_on.2
By: SendEventPort
P [1786] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
            and alarm_signals@now
            and Occurs(alarm_signals,now) >>
S [1788] ->
Q [1652] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
``` -/
theorem «turn_on.2.1» : holds (cond% << turn_on_2_1 : alarm_signals~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) and alarm_signals@now
      and Occurs(alarm_signals,now))
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1

/-- Alarm_Signal_Thread.i: <<P>> -> <<P1>> in sequential composition for pause

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::pause
By: reduce succession
P [1793] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused)
                or (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused) >>
S [1799] ->
Q [1800] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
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

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[alarm_signals.itm.value := choice]>> for assignment (Assignment, wp) in pause.2

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::pause.2
By: Assignment
P [1800] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>
S [1799] ->
Q [1803] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>
``` -/
theorem «pause.2.1» : holds (cond% << pause_2_1 :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
      or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
      or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP

/-- Alarm_Signal_Thread.i: <<P and alarm_signals@now and Occurs(alarm_signals,now)>> -> <<Q>> for output on event port alarm_signals (SendEventPort) in pause.3

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::pause.3
By: SendEventPort
P [1803] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
            and alarm_signals@now
            and Occurs(alarm_signals,now) >>
S [1806] ->
Q [1655] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused >>
``` -/
theorem «pause.3.1» : holds (cond% << pause_3_1 : alarm_signals~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
      or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused) and alarm_signals@now
      and Occurs(alarm_signals,now))
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
      or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1

/-- Alarm_Signal_Thread.i: <<P>> -> <<P1>> in sequential composition for turn_off

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::turn_off
By: reduce succession
P [1811] << ((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
                and (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused)))
                and (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused))
                >>
S [1818] ->
Q [1819] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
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

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[alarm_signals.itm.value := choice]>> for assignment (Assignment, wp) in turn_off.2

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::turn_off.2
By: Assignment
P [1819] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
S [1818] ->
Q [1821] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
``` -/
theorem «turn_off.2.1» : holds (cond% << turn_off_2_1 :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
    implies
    (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP

/-- Alarm_Signal_Thread.i: <<P and alarm_signals@now and Occurs(alarm_signals,now)>> -> <<Q>> for output on event port alarm_signals (SendEventPort) in turn_off.3

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::turn_off.3
By: SendEventPort
P [1821] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
            and alarm_signals@now
            and Occurs(alarm_signals,now) >>
S [1823] ->
Q [1659] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
``` -/
theorem «turn_off.3.1» : holds (cond% << turn_off_3_1 : alarm_signals~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)) and alarm_signals@now
      and Occurs(alarm_signals,now))
    implies
    (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[choice := iPCA_Types::AlarmInactivation::On]>> for assignment (Assignment, wp) in pause_ends.1

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::pause_ends.1
By: Assignment
P [1655] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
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
S [1833] ->
Q [1834] << (AlarmInactivation::On) = AlarmInactivation::On >>
``` -/
theorem «pause_ends.1.1» :
    holds (cond% << pause_ends_1_1 : cp_inactivation,network_inactivation,network_lost,stop_button_pressed,alarm_signals,paused~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
      or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused) and TimedOut({alarm_signals},600.0,now)
      and (forall u~Instant in birth(paused) ., now are not ((cp_inactivation@u
      and (exists v~Item that v in I[[cp_inactivation::incomingBuffer::elements,u]]))
      or (network_inactivation@u and (exists v~Item that v in I[[network_inactivation::incomingBuffer::elements,u]]))
      or TimedOut({alarm_signals},600.0,u) or (stop_button_pressed@u
      and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (network_lost@u and (exists v~Item that v in I[[network_lost::incomingBuffer::elements,u]])))))
    implies
    ((AlarmInactivation::On) = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rfl

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On]>> for assignment (Assignment, wp) in pause_ends.2

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::pause_ends.2
By: Assignment
P [1834] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
S [1836] ->
Q [1837] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and (AlarmInactivation::On) = AlarmInactivation::On >>
``` -/
theorem «pause_ends.2.1» : holds (cond% << pause_ends_2_1 :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On and (AlarmInactivation::On) = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP, rfl⟩

/-- Alarm_Signal_Thread.i: <<P and alarm_signals@now and Occurs(alarm_signals,now)>> -> <<Q>> for output on event port alarm_signals (SendEventPort) in pause_ends.3

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::pause_ends.3
By: SendEventPort
P [1837] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On)
            and alarm_signals@now
            and Occurs(alarm_signals,now) >>
S [1840] ->
Q [1652] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
``` -/
theorem «pause_ends.3.1» : holds (cond% << pause_ends_3_1 : alarm_signals~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
      and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On) and alarm_signals@now
      and Occurs(alarm_signals,now))
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1.1

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in stop_paused.1

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::stop_paused.1
By: Accept
P [1655] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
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
S [1850] ->
Q [1851] << stop_button_pressed@now >>
``` -/
theorem «stop_paused.1.1» :
    holds (cond% << stop_paused_1_1 : cp_inactivation,network_inactivation,network_lost,stop_button_pressed,alarm_signals,paused~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
      or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
      and (stop_button_pressed@now and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(paused) ., now are not ((cp_inactivation@u
      and (exists v~Item that v in I[[cp_inactivation::incomingBuffer::elements,u]]))
      or (network_inactivation@u and (exists v~Item that v in I[[network_inactivation::incomingBuffer::elements,u]]))
      or TimedOut({alarm_signals},600.0,u) or (stop_button_pressed@u
      and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (network_lost@u and (exists v~Item that v in I[[network_lost::incomingBuffer::elements,u]])))))
    implies
    (stop_button_pressed@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.2.1.1

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[choice := iPCA_Types::AlarmInactivation::On]>> for assignment (Assignment, wp) in stop_paused.2

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::stop_paused.2
By: Assignment
P [1851] << stop_button_pressed@now >>
S [1852] ->
Q [1853] << (AlarmInactivation::On) = AlarmInactivation::On >>
``` -/
theorem «stop_paused.2.1» : holds (cond% << stop_paused_2_1 : stop_button_pressed~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((stop_button_pressed@now)
    implies
    ((AlarmInactivation::On) = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rfl

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On]>> for assignment (Assignment, wp) in stop_paused.3

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::stop_paused.3
By: Assignment
P [1853] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
S [1855] ->
Q [1856] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and (AlarmInactivation::On) = AlarmInactivation::On >>
``` -/
theorem «stop_paused.3.1» : holds (cond% << stop_paused_3_1 :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On and (AlarmInactivation::On) = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP, rfl⟩

/-- Alarm_Signal_Thread.i: <<P and alarm_signals@now and Occurs(alarm_signals,now)>> -> <<Q>> for output on event port alarm_signals (SendEventPort) in stop_paused.4

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::stop_paused.4
By: SendEventPort
P [1856] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On)
            and alarm_signals@now
            and Occurs(alarm_signals,now) >>
S [1859] ->
Q [1652] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
``` -/
theorem «stop_paused.4.1» : holds (cond% << stop_paused_4_1 : alarm_signals~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
      and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On) and alarm_signals@now
      and Occurs(alarm_signals,now))
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1.1

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q>> for input on port stop_button_pressed (Accept) in stop_silenced.1

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::stop_silenced.1
By: Accept
P [1659] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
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
S [1869] ->
Q [1870] << stop_button_pressed@now >>
``` -/
theorem «stop_silenced.1.1» :
    holds (cond% << stop_silenced_1_1 : cp_inactivation,network_inactivation,network_lost,stop_button_pressed,silenced~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
      and (stop_button_pressed@now and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(silenced) ., now are not ((cp_inactivation@u
      and (exists v~Item that v in I[[cp_inactivation::incomingBuffer::elements,u]]))
      or (network_inactivation@u and (exists v~Item that v in I[[network_inactivation::incomingBuffer::elements,u]]))
      or (stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (network_lost@u and (exists v~Item that v in I[[network_lost::incomingBuffer::elements,u]])))))
    implies
    (stop_button_pressed@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.2.1.1

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[choice := iPCA_Types::AlarmInactivation::On]>> for assignment (Assignment, wp) in stop_silenced.2

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::stop_silenced.2
By: Assignment
P [1870] << stop_button_pressed@now >>
S [1871] ->
Q [1872] << (AlarmInactivation::On) = AlarmInactivation::On >>
``` -/
theorem «stop_silenced.2.1» : holds (cond% << stop_silenced_2_1 : stop_button_pressed~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((stop_button_pressed@now)
    implies
    ((AlarmInactivation::On) = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rfl

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On]>> for assignment (Assignment, wp) in stop_silenced.3

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::stop_silenced.3
By: Assignment
P [1872] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
S [1874] ->
Q [1875] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and (AlarmInactivation::On) = AlarmInactivation::On >>
``` -/
theorem «stop_silenced.3.1» : holds (cond% << stop_silenced_3_1 :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On and (AlarmInactivation::On) = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP, rfl⟩

/-- Alarm_Signal_Thread.i: <<P and alarm_signals@now and Occurs(alarm_signals,now)>> -> <<Q>> for output on event port alarm_signals (SendEventPort) in stop_silenced.4

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::stop_silenced.4
By: SendEventPort
P [1875] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On)
            and alarm_signals@now
            and Occurs(alarm_signals,now) >>
S [1878] ->
Q [1652] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
``` -/
theorem «stop_silenced.4.1» : holds (cond% << stop_silenced_4_1 : alarm_signals~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
      and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On) and alarm_signals@now
      and Occurs(alarm_signals,now))
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1.1

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q>> for input on port network_lost (Accept) in network_lost_paused.1

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::network_lost_paused.1
By: Accept
P [1655] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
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
S [1888] ->
Q [1889] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
                and network_lost@now >>
``` -/
theorem «network_lost_paused.1.1» :
    holds (cond% << network_lost_paused_1_1 : cp_inactivation,network_inactivation,network_lost,stop_button_pressed,alarm_signals,paused~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
      or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
      and (network_lost@now and (exists v~Item that v in I[[network_lost::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(paused) ., now are not ((cp_inactivation@u
      and (exists v~Item that v in I[[cp_inactivation::incomingBuffer::elements,u]]))
      or (network_inactivation@u and (exists v~Item that v in I[[network_inactivation::incomingBuffer::elements,u]]))
      or TimedOut({alarm_signals},600.0,u) or (stop_button_pressed@u
      and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (network_lost@u and (exists v~Item that v in I[[network_lost::incomingBuffer::elements,u]])))))
    implies
    ((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
      or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused) and network_lost@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1, hP.2.1.1⟩

/-- Alarm_Signal_Thread.i: <<Q1>> -> <<Q>> in sequential composition for network_lost_paused

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::network_lost_paused
By: reduce succession
P [1889] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
                and network_lost@now >>
S [1893] ->
Q [1663] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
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

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[choice := iPCA_Types::AlarmInactivation::On]>> for assignment (Assignment, wp) in reactivate_paused.1

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::reactivate_paused.1
By: Assignment
P [1663] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
            and (I[[Alarm_Signal_Thread::by_network,now]] = true) >>
S [1902] ->
Q [1903] << (AlarmInactivation::On) = AlarmInactivation::On >>
``` -/
theorem «reactivate_paused.1.1» : holds (cond% << reactivate_paused_1_1 :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
      or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
      and (I[[Alarm_Signal_Thread::by_network,now]] = true))
    implies
    ((AlarmInactivation::On) = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rfl

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On]>> for assignment (Assignment, wp) in reactivate_paused.2

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::reactivate_paused.2
By: Assignment
P [1903] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
S [1905] ->
Q [1906] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and (AlarmInactivation::On) = AlarmInactivation::On >>
``` -/
theorem «reactivate_paused.2.1» : holds (cond% << reactivate_paused_2_1 :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On and (AlarmInactivation::On) = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP, rfl⟩

/-- Alarm_Signal_Thread.i: <<P and alarm_signals@now and Occurs(alarm_signals,now)>> -> <<Q>> for output on event port alarm_signals (SendEventPort) in reactivate_paused.3

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::reactivate_paused.3
By: SendEventPort
P [1906] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On)
            and alarm_signals@now
            and Occurs(alarm_signals,now) >>
S [1909] ->
Q [1652] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
``` -/
theorem «reactivate_paused.3.1» : holds (cond% << reactivate_paused_3_1 : alarm_signals~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
      and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On) and alarm_signals@now
      and Occurs(alarm_signals,now))
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1.1

/-- Alarm_Signal_Thread.i: <<M(lost_paused) and x>> -> <<M(paused)>> for keep_paused: lost_paused-[x]->paused{}

`P implies Q` at every instant `now`.

```
P [1663] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
                or I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Audio_Paused)
            and (not (I[[Alarm_Signal_Thread::by_network,now]] = true)) >>
S [1914] ->
Q [1655] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::Alarm_Paused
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

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q>> for input on port network_lost (Accept) in network_lost_silenced.1

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::network_lost_silenced.1
By: Accept
P [1659] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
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
S [1924] ->
Q [1925] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
                and network_lost@now >>
``` -/
theorem «network_lost_silenced.1.1» :
    holds (cond% << network_lost_silenced_1_1 : cp_inactivation,network_inactivation,network_lost,stop_button_pressed,silenced~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
      and (network_lost@now and (exists v~Item that v in I[[network_lost::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(silenced) ., now are not ((cp_inactivation@u
      and (exists v~Item that v in I[[cp_inactivation::incomingBuffer::elements,u]]))
      or (network_inactivation@u and (exists v~Item that v in I[[network_inactivation::incomingBuffer::elements,u]]))
      or (stop_button_pressed@u and (exists v~Item that v in I[[stop_button_pressed::incomingBuffer::elements,u]]))
      or (network_lost@u and (exists v~Item that v in I[[network_lost::incomingBuffer::elements,u]])))))
    implies
    ((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)) and network_lost@now)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1, hP.2.1.1⟩

/-- Alarm_Signal_Thread.i: <<Q1>> -> <<Q>> in sequential composition for network_lost_silenced

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::network_lost_silenced
By: reduce succession
P [1925] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
                and network_lost@now >>
S [1928] ->
Q [1667] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
``` -/
theorem «network_lost_silenced.2» : holds (cond% << network_lost_silenced_2 : network_lost~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)) and network_lost@now)
    implies
    (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[choice := iPCA_Types::AlarmInactivation::On]>> for assignment (Assignment, wp) in reactivate_silenced.1

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::reactivate_silenced.1
By: Assignment
P [1667] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
            and (I[[Alarm_Signal_Thread::by_network,now]] = true) >>
S [1937] ->
Q [1938] << (AlarmInactivation::On) = AlarmInactivation::On >>
``` -/
theorem «reactivate_silenced.1.1» : holds (cond% << reactivate_silenced_1_1 :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
      and (I[[Alarm_Signal_Thread::by_network,now]] = true))
    implies
    ((AlarmInactivation::On) = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rfl

/-- Alarm_Signal_Thread.i: <<P>> -> <<Q[alarm_signals.itm.value := iPCA_Types::AlarmInactivation::On]>> for assignment (Assignment, wp) in reactivate_silenced.2

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::reactivate_silenced.2
By: Assignment
P [1938] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
S [1940] ->
Q [1941] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and (AlarmInactivation::On) = AlarmInactivation::On >>
``` -/
theorem «reactivate_silenced.2.1» : holds (cond% << reactivate_silenced_2_1 :  :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    ((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On and (AlarmInactivation::On) = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP, rfl⟩

/-- Alarm_Signal_Thread.i: <<P and alarm_signals@now and Occurs(alarm_signals,now)>> -> <<Q>> for output on event port alarm_signals (SendEventPort) in reactivate_silenced.3

`P implies Q` at every instant `now`.

```
From: Alarm_Signal_Thread.i::reactivate_silenced.3
By: SendEventPort
P [1941] << (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
                and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On)
            and alarm_signals@now
            and Occurs(alarm_signals,now) >>
S [1944] ->
Q [1652] << I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On >>
``` -/
theorem «reactivate_silenced.3.1» : holds (cond% << reactivate_silenced_3_1 : alarm_signals~Occurrence :
    ((I[[Alarm_Signal_Thread::by_network,now]] = true or I[[Alarm_Signal_Thread::by_network,now]] = false))
    implies
    (((I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On
      and I[[alarm_signals::itm::value,now]] = AlarmInactivation::On) and alarm_signals@now
      and Occurs(alarm_signals,now))
    implies
    (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1.1

/-- Alarm_Signal_Thread.i: <<M(lost_silenced) and x>> -> <<M(silenced)>> for keep_silenced: lost_silenced-[x]->silenced{}

`P implies Q` at every instant `now`.

```
P [1667] << (not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On))
            and (not (I[[Alarm_Signal_Thread::by_network,now]] = true)) >>
S [1949] ->
Q [1659] << not (I[[Alarm_Signal_Thread::choice,now]] = AlarmInactivation::On) >>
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

end ASG_2.Alarm_Signal_Thread.i
