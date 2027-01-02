import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# FL_2:  FL_1.po with atomic actions reduced

Generated from `FL_2.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace FL_2.Failure_LED.i

/-- Failure_LED.i: <<P>> -> <<Q[light.itm.value := false]>> for assignment (Assignment, wp) in led0.1

`P implies Q` at every instant `now`.

```
From: Failure_LED.i::led0.1
By: Assignment
P [130] << seconds(now) = 0 >>
S [143] ->
Q [144] << false = false >>
``` -/
theorem «led0.1.1» : holds (cond% << led0_1_1 : illuminate~Occurrence :
    ((illuminate@now implies ((exists t~Instant that t <= now and
      (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true)))))
    implies
    ((seconds(now) = 0)
    implies
    (false = false)) >>) := by
  po_tauto

/-- Failure_LED.i: <<P>> -> <<V(light)>> for output on data port light (SendDataPort) in led0.2

`P implies Q` at every instant `now`.

```
From: Failure_LED.i::led0.2
By: SendDataPort
P [144] << I[[light::itm::value,now]] = false >>
S [145] ->
Q [111] << I[[light::itm::value,now]] = true implies HW_FAILED() >>
``` -/
theorem «led0.2.1» : holds (cond% << led0_2_1 : illuminate~Occurrence :
    ((illuminate@now implies ((exists t~Instant that t <= now and
      (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true)))))
    implies
    ((I[[light::itm::value,now]] = false)
    implies
    (I[[light::itm::value,now]] = true implies (exists t~Instant that t <= now
      and (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true)))) >>) := by
  repeat intro _
  rename_i h h2
  exact absurd (Eq.trans (Eq.symm h2) h) trueItem_ne_falseItem

/-- Failure_LED.i: <<P>> -> <<Q>> for input on port illuminate (Accept) in led1.1

`P implies Q` at every instant `now`.

```
From: Failure_LED.i::led1.1
By: Accept
P [132] << (I[[light::itm::value,now]] = false)
           and (illuminate@now and (exists v~Item that
                                      v in I[[illuminate::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(run) ., now are
                  not ((illuminate@u and (exists v~Item that
                                            v in I[[illuminate::incomingBuffer::elements,u]]))
                                                or (stop@u and (exists v~Item that
                                                      v in I[[stop::incomingBuffer::elements,u]]))))
                                                          >>
S [155] ->
Q [156] << HW_FAILED() >>
``` -/
theorem «led1.1.1» : holds (cond% << led1_1_1 : illuminate,stop,run~Occurrence :
    ((illuminate@now implies ((exists t~Instant that t <= now and
      (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true)))))
    implies
    (((I[[light::itm::value,now]] = false) and (illuminate@now
      and (exists v~Item that v in I[[illuminate::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(run) ., now are not ((illuminate@u
      and (exists v~Item that v in I[[illuminate::incomingBuffer::elements,u]]))
      or (stop@u and (exists v~Item that v in I[[stop::incomingBuffer::elements,u]])))))
    implies
    ((exists t~Instant that t <= now and (I[[iPCA_Assertions::POST_FAIL,t]] = true
      or I[[iPCA_Assertions::RAM_FAIL,t]] = true or I[[iPCA_Assertions::ROM_FAIL,t]] = true
      or I[[iPCA_Assertions::CPU_FAIL,t]] = true or I[[iPCA_Assertions::TM_FAIL,t]] = true)))) >>) := by
  repeat intro _
  rename_i hA h
  exact hA h.2.1.1

/-- Failure_LED.i: <<P>> -> <<Q[light.itm.value := true { // BLESS light!(true) }]>> for assignment (Assignment, wp) in led1.2

`P implies Q` at every instant `now`.

```
From: Failure_LED.i::led1.2
By: Assignment
P [156] << HW_FAILED() >>
S [157] ->
Q [158] << true = true and HW_FAILED() >>
``` -/
theorem «led1.2.1» : holds (cond% << led1_2_1 : illuminate~Occurrence :
    ((illuminate@now implies ((exists t~Instant that t <= now and
      (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true)))))
    implies
    (((exists t~Instant that t <= now and (I[[iPCA_Assertions::POST_FAIL,t]] = true
      or I[[iPCA_Assertions::RAM_FAIL,t]] = true or I[[iPCA_Assertions::ROM_FAIL,t]] = true
      or I[[iPCA_Assertions::CPU_FAIL,t]] = true or I[[iPCA_Assertions::TM_FAIL,t]] = true)))
    implies
    (true = true and (exists t~Instant that t <= now and (I[[iPCA_Assertions::POST_FAIL,t]] = true
      or I[[iPCA_Assertions::RAM_FAIL,t]] = true or I[[iPCA_Assertions::ROM_FAIL,t]] = true
      or I[[iPCA_Assertions::CPU_FAIL,t]] = true or I[[iPCA_Assertions::TM_FAIL,t]] = true)))) >>) := by
  repeat intro _
  rename_i h
  exact ⟨rfl, h⟩

/-- Failure_LED.i: <<P>> -> <<V(light)>> for output on data port light (SendDataPort) in led1.3

`P implies Q` at every instant `now`.

```
From: Failure_LED.i::led1.3
By: SendDataPort
P [158] << I[[light::itm::value,now]] = true and HW_FAILED() >>
S [159] ->
Q [111] << I[[light::itm::value,now]] = true implies HW_FAILED() >>
``` -/
theorem «led1.3.1» : holds (cond% << led1_3_1 : illuminate~Occurrence :
    ((illuminate@now implies ((exists t~Instant that t <= now and
      (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true)))))
    implies
    ((I[[light::itm::value,now]] = true and (exists t~Instant that t <= now
      and (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true)))
    implies
    (I[[light::itm::value,now]] = true implies (exists t~Instant that t <= now
      and (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true)))) >>) := by
  repeat intro _
  rename_i h _
  exact h.2

/-- Failure_LED.i: <<P>> -> <<Q>> for input on port stop (Accept) in led2.1

`P implies Q` at every instant `now`.

```
From: Failure_LED.i::led2.1
By: Accept
P [132] << (I[[light::itm::value,now]] = false)
           and (stop@now and (exists v~Item that
                                v in I[[stop::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(run) ., now are
                  not ((illuminate@u and (exists v~Item that
                                            v in I[[illuminate::incomingBuffer::elements,u]]))
                                                or (stop@u and (exists v~Item that
                                                      v in I[[stop::incomingBuffer::elements,u]]))))
                                                          >>
S [169] ->
Q [170] << stop@now >>
``` -/
theorem «led2.1.1» : holds (cond% << led2_1_1 : illuminate,stop,run~Occurrence :
    ((illuminate@now implies ((exists t~Instant that t <= now and
      (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true)))))
    implies
    (((I[[light::itm::value,now]] = false) and (stop@now and (exists v~Item that v in
      I[[stop::incomingBuffer::elements,now]])) and (forall u~Instant in birth(run) ., now are not
      ((illuminate@u and (exists v~Item that v in I[[illuminate::incomingBuffer::elements,u]]))
      or (stop@u and (exists v~Item that v in I[[stop::incomingBuffer::elements,u]])))))
    implies
    (stop@now)) >>) := by
  po_tauto

/-- Failure_LED.i: <<P>> -> <<Q>> for input on port stop (Accept) in led3.1

`P implies Q` at every instant `now`.

```
From: Failure_LED.i::led3.1
By: Accept
P [135] << (I[[light::itm::value,now]] = true and HW_FAILED())
           and (stop@now and (exists v~Item that
                                v in I[[stop::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(lit) ., now are
                  not (stop@u and (exists v~Item that
                                     v in I[[stop::incomingBuffer::elements,u]]))) >>
S [180] ->
Q [181] << stop@now >>
``` -/
theorem «led3.1.1» : holds (cond% << led3_1_1 : illuminate,stop,lit~Occurrence :
    ((illuminate@now implies ((exists t~Instant that t <= now and
      (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true)))))
    implies
    (((I[[light::itm::value,now]] = true and (exists t~Instant that t <= now
      and (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true))) and (stop@now
      and (exists v~Item that v in I[[stop::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(lit) ., now are not (stop@u
      and (exists v~Item that v in I[[stop::incomingBuffer::elements,u]]))))
    implies
    (stop@now)) >>) := by
  po_tauto

end FL_2.Failure_LED.i
