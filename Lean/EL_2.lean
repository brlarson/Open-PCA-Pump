import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# EL_2:  EL_1.po with atomic actions reduced

Generated from `EL_2.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace EL_2.Event_Logger_Thread.i

/-- Event_Logger_Thread.i: <<M(run)>> -> <<I>> from invariant I when complete state run has Assertion <<M(run)>> in its definition.

`P implies Q` at every instant `now`.

```
P [1112] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) >>
S [1111] ->
Q [1084] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) >>
``` -/
theorem run_invariant : holds (cond% << run_invariant : log_event~Occurrence :
    (((I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]]))
      and ((I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]])) =
      I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])) and (0 <= I[[Event_Logger_Thread::event_count,now]])
      and (log_event@now implies (I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])))
    implies
    (((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k)) and size(I[[Event_Logger_Thread::log,now]]) =
      valNat(I[[Event_Logger_Thread::event_count,now]]))
    implies
    ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k)))) >>) := by
  po_tauto

/-- Event_Logger_Thread.i: <<M(powerOn) and x>> -> <<M(run)>> for elt0: powerOn-[x]->run{}

`P implies Q` at every instant `now`.

```
P [1108] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) >>
S [1119] ->
Q [1112] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) >>
``` -/
theorem elt0 : holds (cond% << elt0 : log_event~Occurrence :
    (((I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]]))
      and ((I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]])) =
      I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])) and (0 <= I[[Event_Logger_Thread::event_count,now]])
      and (log_event@now implies (I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])))
    implies
    (((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k)) and size(I[[Event_Logger_Thread::log,now]]) =
      valNat(I[[Event_Logger_Thread::event_count,now]]))
    implies
    ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k)) and size(I[[Event_Logger_Thread::log,now]]) =
      valNat(I[[Event_Logger_Thread::event_count,now]]))) >>) := by
  po_tauto

/-- Event_Logger_Thread.i: <<P>> -> <<Q>> for input on port log_event (Accept) in elt1.1

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::elt1.1
By: Accept
P [1112] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]))
            and (log_event@now and (exists v~Item that
                                      v in I[[log_event::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(run) ., now are
                   not ((log_event@u and (exists v~Item that
                                            v in I[[log_event::incomingBuffer::elements,u]]))
                                                or (get_event_log@u and (exists v~Item that
                                                      v in
                                                  I[[get_event_log::incomingBuffer::elements,u]]))))
                                                          >>
S [1128] ->
Q [1129] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and log_event@now
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]))
            and (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])) >>
``` -/
theorem «elt1.1.1» : holds (cond% << elt1_1_1 : get_event_log,log_event,run~Occurrence :
    (((I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]]))
      and ((I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]])) =
      I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])) and (0 <= I[[Event_Logger_Thread::event_count,now]])
      and (log_event@now implies (I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])))
    implies
    ((((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k)) and size(I[[Event_Logger_Thread::log,now]]) =
      valNat(I[[Event_Logger_Thread::event_count,now]])) and (log_event@now
      and (exists v~Item that v in I[[log_event::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(run) ., now are not ((log_event@u
      and (exists v~Item that v in I[[log_event::incomingBuffer::elements,u]]))
      or (get_event_log@u and (exists v~Item that v in I[[get_event_log::incomingBuffer::elements,u]])))))
    implies
    (((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k)) and log_event@now
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]))
      and ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
      I[[Event_Logger_Thread::log,now]]#(k) = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])))) >>) := by
  po_tauto

/-- Event_Logger_Thread.i: <<P>> -> <<Q[an_event := log_event.itm.value]>> for assignment (Assignment, wp) in elt1.2

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::elt1.2
By: Assignment
P [1129] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and log_event@now
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]))
            and (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])) >>
S [1132] ->
Q [1136] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) >>
``` -/
theorem «elt1.2.1» : holds (cond% << elt1_2_1 : log_event~Occurrence :
    (((I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]]))
      and ((I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]])) =
      I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])) and (0 <= I[[Event_Logger_Thread::event_count,now]])
      and (log_event@now implies (I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])))
    implies
    ((((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k)) and log_event@now
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]))
      and ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
      I[[Event_Logger_Thread::log,now]]#(k) = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])))
    implies
    ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k)) and I[[log_event::itm::value,now]] =
      I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] and size(I[[Event_Logger_Thread::log,now]]) =
      valNat(I[[Event_Logger_Thread::event_count,now]]))) >>) := by
  po_tauto

/-- Event_Logger_Thread.i: <<P>> -> <<Q[event_count := event_count + 1]>> for assignment (Assignment, wp) in elt1.3

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::elt1.3
By: Assignment
P [1136] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and I[[Event_Logger_Thread::an_event,now]] =
                I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) >>
S [1141] ->
Q [1142] << (forall k~Nat in 1 .. (valNat((I[[Event_Logger_Thread::event_count,now]] + 1)) - 1) are
               I[[Event_Logger_Thread::log,now]]#(k) =
                   I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k))
                   and I[[Event_Logger_Thread::an_event,now]] =
                   I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]
                   and size(I[[Event_Logger_Thread::log,now]]) =
                   valNat((I[[Event_Logger_Thread::event_count,now]] + 1)) - 1
                   and 1 <= valNat((I[[Event_Logger_Thread::event_count,now]] + 1)) >>
``` -/
theorem «elt1.3.1» : holds (cond% << elt1_3_1 : log_event~Occurrence :
    (((I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]]))
      and ((I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]])) =
      I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])) and (0 <= I[[Event_Logger_Thread::event_count,now]])
      and (log_event@now implies (I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])))
    implies
    (((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k)) and I[[Event_Logger_Thread::an_event,now]] =
      I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] and size(I[[Event_Logger_Thread::log,now]]) =
      valNat(I[[Event_Logger_Thread::event_count,now]]))
    implies
    ((forall k~Nat in 1 .. (valNat((I[[Event_Logger_Thread::event_count,now]] + 1)) - 1) are
      I[[Event_Logger_Thread::log,now]]#(k) = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k))
      and I[[Event_Logger_Thread::an_event,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]
      and size(I[[Event_Logger_Thread::log,now]]) = valNat((I[[Event_Logger_Thread::event_count,now]] + 1)) - 1
      and 1 <= valNat((I[[Event_Logger_Thread::event_count,now]] + 1)))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- event_count is an integer n >= 0 (its typing):  (n + 1) - 1 is n, and 1 <= n + 1
  obtain ⟨-, -, hc0, -⟩ := hA
  obtain ⟨m, n, hm, hn, hmn⟩ := hc0
  have hm' : ((0 : ℕ) : ℤ) = m := isInt_ofInt.mp hm
  unfold IsInt at hn
  have hv1 : valNat (ofInt n + 1) = (n + 1).toNat := by
    show valNat (ofInt n + ofInt 1) = _
    rw [ofInt_add, valNat_ofInt]
  have h1 : (n + 1).toNat - 1 = n.toNat := by omega
  obtain ⟨hE, ha, hs⟩ := hP
  rw [hn, valNat_ofInt] at hE hs
  rw [hn, hv1, h1]
  refine ⟨hE, ha, hs, ?_⟩
  show 1 ≤ (n + 1).toNat
  omega

/-- Event_Logger_Thread.i: <<P>> -> <<Q[log := (log, an_event)]>> for assignment (Assignment, wp) in elt1.4

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::elt1.4
By: Assignment
P [1142] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) - 1)
                and I[[Event_Logger_Thread::an_event,now]] =
                I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) - 1
                and 1 <= valNat(I[[Event_Logger_Thread::event_count,now]]) >>
S [1148] ->
Q [1149] << (if (valNat(I[[Event_Logger_Thread::event_count,now]])) =
                size(I[[Event_Logger_Thread::log,now]]) + 1
                then I[[Event_Logger_Thread::an_event,now]]
                else
              I[[Event_Logger_Thread::log,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]])))
                = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] and AXIOM_NER()
                and (forall k~Nat in 1 .. (valNat(I[[Event_Logger_Thread::event_count,now]]) - 1)
                are
                       (if (k) = size(I[[Event_Logger_Thread::log,now]]) + 1
                           then I[[Event_Logger_Thread::an_event,now]]
                           else I[[Event_Logger_Thread::log,now]]#(k)) =
                           I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k))
                           and (size(I[[Event_Logger_Thread::log,now]]) + 1) =
                           valNat(I[[Event_Logger_Thread::event_count,now]]) >>
``` -/
theorem «elt1.4.1» : holds (cond% << elt1_4_1 : log_event~Occurrence :
    (((I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]]))
      and ((I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]])) =
      I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])) and (0 <= I[[Event_Logger_Thread::event_count,now]])
      and (log_event@now implies (I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])))
    implies
    (((forall k~Nat in 1 .. (valNat(I[[Event_Logger_Thread::event_count,now]]) - 1) are
      I[[Event_Logger_Thread::log,now]]#(k) = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k))
      and I[[Event_Logger_Thread::an_event,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) - 1
      and 1 <= valNat(I[[Event_Logger_Thread::event_count,now]]))
    implies
    ((if (valNat(I[[Event_Logger_Thread::event_count,now]])) = size(I[[Event_Logger_Thread::log,now]]) + 1
      then I[[Event_Logger_Thread::an_event,now]] else
      I[[Event_Logger_Thread::log,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]]))) =
      I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] and
      (I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]])) =
      I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]) and (forall k~Nat in 1 ..
      (valNat(I[[Event_Logger_Thread::event_count,now]]) - 1) are
      (if (k) = size(I[[Event_Logger_Thread::log,now]]) + 1 then I[[Event_Logger_Thread::an_event,now]]
      else I[[Event_Logger_Thread::log,now]]#(k)) = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k))
      and (size(I[[Event_Logger_Thread::log,now]]) + 1) = valNat(I[[Event_Logger_Thread::event_count,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the log held c - 1 records, c >= 1:  the one appended is at c = size + 1, an_event,
  -- NEW_EVENT_RECORD;  those before it, at k <= c - 1 = size, are the log's (ELT(c - 1))
  simp only [PO.dsl_and, PO.dsl_eq] at hA hP ⊢
  obtain ⟨-, hNER, -, -⟩ := hA
  obtain ⟨hE, ha, hs, h1c⟩ := hP
  have h1c' : _ ≤ _ := h1c
  refine ⟨?_, hNER, ?_, ?_⟩
  · rw [if_pos (by omega)]
    exact ha
  · intro k hk
    have hk2 := hk.2
    rw [if_neg (by omega)]
    exact hE k hk
  · omega

/-- Event_Logger_Thread.i: <<Q4>> -> <<Q>> in sequential composition for elt1

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::elt1
By: reduce succession
P [1149] << I[[Event_Logger_Thread::log,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]])) =
                I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] and AXIOM_NER()
                and ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) - 1)
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) >>
S [1154] ->
Q [1112] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) >>
``` -/
theorem «elt1.5» : holds (cond% << elt1_5 : log_event~Occurrence :
    (((I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]]))
      and ((I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]])) =
      I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])) and (0 <= I[[Event_Logger_Thread::event_count,now]])
      and (log_event@now implies (I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])))
    implies
    ((I[[Event_Logger_Thread::log,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]])) =
      I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] and
      (I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]])) =
      I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]) and (forall k~Nat in 1 ..
      (valNat(I[[Event_Logger_Thread::event_count,now]]) - 1) are I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k)) and size(I[[Event_Logger_Thread::log,now]]) =
      valNat(I[[Event_Logger_Thread::event_count,now]]))
    implies
    ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k)) and size(I[[Event_Logger_Thread::log,now]]) =
      valNat(I[[Event_Logger_Thread::event_count,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- ELT(c):  the first c - 1 records by ELT(c - 1), the c-th the new event record, the event
  -- log's c-th (AXIOM_NER)
  simp only [PO.dsl_and, PO.dsl_eq] at hP ⊢
  obtain ⟨hlast, hNER, hE, hs⟩ := hP
  refine ⟨?_, hs⟩
  intro k hk
  have hk1 := hk.1
  have hk2 := hk.2
  rcases eq_or_lt_of_le hk2 with h | h
  · rw [h]
    exact hlast.trans hNER.symm
  · exact hE k ⟨hk1, by omega⟩

/-- Event_Logger_Thread.i: <<P>> -> <<Q>> for input on port get_event_log (Accept) in elt2.1

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::elt2.1
By: Accept
P [1112] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]))
            and (get_event_log@now and (exists v~Item that
                                          v in I[[get_event_log::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(run) ., now are
                   not ((log_event@u and (exists v~Item that
                                            v in I[[log_event::incomingBuffer::elements,u]]))
                                                or (get_event_log@u and (exists v~Item that
                                                      v in
                                                  I[[get_event_log::incomingBuffer::elements,u]]))))
                                                          >>
S [1163] ->
Q [1164] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and get_event_log@now
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]))
            and (AXIOM_LOG() and ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])) >>
``` -/
theorem «elt2.1.1» : holds (cond% << elt2_1_1 : get_event_log,log_event,run~Occurrence :
    (((I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]]))
      and ((I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]])) =
      I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])) and (0 <= I[[Event_Logger_Thread::event_count,now]])
      and (log_event@now implies (I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])))
    implies
    ((((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k)) and size(I[[Event_Logger_Thread::log,now]]) =
      valNat(I[[Event_Logger_Thread::event_count,now]])) and (get_event_log@now
      and (exists v~Item that v in I[[get_event_log::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(run) ., now are not ((log_event@u
      and (exists v~Item that v in I[[log_event::incomingBuffer::elements,u]]))
      or (get_event_log@u and (exists v~Item that v in I[[get_event_log::incomingBuffer::elements,u]])))))
    implies
    (((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k)) and get_event_log@now
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]))
      and ((I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]])
      and (forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
      I[[Event_Logger_Thread::log,now]]#(k) = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])))) >>) := by
  po_tauto

/-- Event_Logger_Thread.i: <<P>> -> <<Q[the_event_log.itm.value.records := log]>> for assignment (Assignment, wp) in elt2.2

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::elt2.2
By: Assignment
P [1164] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and get_event_log@now
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]))
            and (AXIOM_LOG() and ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])) >>
S [1167] ->
Q [1171] << AXIOM_LOG() and ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]]
                >>
``` -/
theorem «elt2.2.1» : holds (cond% << elt2_2_1 : get_event_log,log_event~Occurrence :
    (((I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]]))
      and ((I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]])) =
      I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])) and (0 <= I[[Event_Logger_Thread::event_count,now]])
      and (log_event@now implies (I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])))
    implies
    ((((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k)) and get_event_log@now
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]))
      and ((I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]])
      and (forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
      I[[Event_Logger_Thread::log,now]]#(k) = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])))
    implies
    ((I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]])
      and (forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
      I[[Event_Logger_Thread::log,now]]#(k) = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]])) >>) := by
  po_tauto

/-- Event_Logger_Thread.i: <<P and the_event_log@now and Occurs(the_event_log,now)>> -> <<Q>> for output on event port the_event_log (SendEventPort) in elt2.3

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::elt2.3
By: SendEventPort
P [1171] << (AXIOM_LOG() and ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and I[[the_event_log::itm::value::records,now]] =
                I[[iPCA_Assertions::EVENT_LOG::records,now]])
            and the_event_log@now
            and Occurs(the_event_log,now) >>
S [1176] ->
Q [1177] << AXIOM_LOG() and ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) >>
``` -/
theorem «elt2.3.1» : holds (cond% << elt2_3_1 : log_event,the_event_log~Occurrence :
    (((I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]]))
      and ((I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]])) =
      I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])) and (0 <= I[[Event_Logger_Thread::event_count,now]])
      and (log_event@now implies (I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])))
    implies
    ((((I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]])
      and (forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
      I[[Event_Logger_Thread::log,now]]#(k) = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and I[[the_event_log::itm::value::records,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]])
      and the_event_log@now and Occurs(the_event_log,now))
    implies
    ((I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]])
      and (forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
      I[[Event_Logger_Thread::log,now]]#(k) = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]))) >>) := by
  po_tauto

/-- Event_Logger_Thread.i: <<Q3>> -> <<Q>> in sequential composition for elt2

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::elt2
By: reduce succession
P [1177] << AXIOM_LOG() and ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) >>
S [1180] ->
Q [1112] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) >>
``` -/
theorem «elt2.4» : holds (cond% << elt2_4 : log_event~Occurrence :
    (((I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]]))
      and ((I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]])) =
      I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])) and (0 <= I[[Event_Logger_Thread::event_count,now]])
      and (log_event@now implies (I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])))
    implies
    (((I[[Event_Logger_Thread::log,now]] = I[[iPCA_Assertions::EVENT_LOG::records,now]])
      and (forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
      I[[Event_Logger_Thread::log,now]]#(k) = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]))
    implies
    ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(k)) and size(I[[Event_Logger_Thread::log,now]]) =
      valNat(I[[Event_Logger_Thread::event_count,now]]))) >>) := by
  po_tauto

end EL_2.Event_Logger_Thread.i
