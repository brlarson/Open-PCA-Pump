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

/-- Failure_LED.i: <<P>> -> <<Q[light.itm.value := illuminate.itm.value { // BLESS light!(true) }]>> for assignment (Assignment, wp) in led1.1

`P implies Q` at every instant `now`.

```
From: Failure_LED.i::led1.1
By: Assignment
P [144] << (illuminate@now and (exists v~Item that
                                  v in I[[illuminate::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(run) ., now are
                  not ((illuminate@u and (exists v~Item that
                                            v in I[[illuminate::incomingBuffer::elements,u]]))
                                                or (stop@u and (exists v~Item that
                                                      v in I[[stop::incomingBuffer::elements,u]]))))
                                                          >>
S [149] ->
Q [150] << (I[[illuminate::itm::value,now]] = true implies HW_FAILED())
               and (HW_FAILED() implies I[[illuminate::itm::value,now]] = true) >>
``` -/
theorem «led1.1.1» : holds (cond% << led1_1_1 : illuminate,stop,run~Occurrence :
    (((I[[illuminate::itm::value,now]] = true implies (exists t~Instant that t <= now
      and (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true))) and ((exists t~Instant that t <= now
      and (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true)) implies I[[illuminate::itm::value,now]] = true)))
    implies
    (((illuminate@now and (exists v~Item that v in I[[illuminate::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(run) ., now are not ((illuminate@u
      and (exists v~Item that v in I[[illuminate::incomingBuffer::elements,u]]))
      or (stop@u and (exists v~Item that v in I[[stop::incomingBuffer::elements,u]])))))
    implies
    ((I[[illuminate::itm::value,now]] = true implies (exists t~Instant that t <= now
      and (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true))) and ((exists t~Instant that t <= now
      and (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true)) implies I[[illuminate::itm::value,now]] = true))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- light is illuminate's value, true iff a hardware failure has occurred (its assumption)
  exact hA

/-- Failure_LED.i: <<P>> -> <<Q>> for input on port stop (Accept) in led2.1

`P implies Q` at every instant `now`.

```
From: Failure_LED.i::led2.1
By: Accept
P [157] << (stop@now and (exists v~Item that
                            v in I[[stop::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(run) ., now are
                  not ((illuminate@u and (exists v~Item that
                                            v in I[[illuminate::incomingBuffer::elements,u]]))
                                                or (stop@u and (exists v~Item that
                                                      v in I[[stop::incomingBuffer::elements,u]]))))
                                                          >>
S [162] ->
Q [163] << stop@now >>
``` -/
theorem «led2.1.1» : holds (cond% << led2_1_1 : illuminate,stop,run~Occurrence :
    (((I[[illuminate::itm::value,now]] = true implies (exists t~Instant that t <= now
      and (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true))) and ((exists t~Instant that t <= now
      and (I[[iPCA_Assertions::POST_FAIL,t]] = true or I[[iPCA_Assertions::RAM_FAIL,t]] = true
      or I[[iPCA_Assertions::ROM_FAIL,t]] = true or I[[iPCA_Assertions::CPU_FAIL,t]] = true
      or I[[iPCA_Assertions::TM_FAIL,t]] = true)) implies I[[illuminate::itm::value,now]] = true)))
    implies
    (((stop@now and (exists v~Item that v in I[[stop::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(run) ., now are not ((illuminate@u
      and (exists v~Item that v in I[[illuminate::incomingBuffer::elements,u]]))
      or (stop@u and (exists v~Item that v in I[[stop::incomingBuffer::elements,u]])))))
    implies
    (stop@now)) >>) := by
  po_tauto

end FL_2.Failure_LED.i
