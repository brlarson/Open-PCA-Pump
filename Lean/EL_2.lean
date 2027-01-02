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
P [1269] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false >>
S [1268] ->
Q [1231] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) >>
``` -/
theorem run_invariant : holds (cond% << run_invariant :  :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (I[[iPCA_Properties::Event_Log_Size,now]] = 1500))
    implies
    (((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = false)
    implies
    ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k)))) >>) := by
  po_tauto

/-- Event_Logger_Thread.i: Serban's Theorem:  disjunction of execute conditions leaving state received, <<M(received)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [1275] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = true >>
S [1274] ->
Q [1319] << (I[[Event_Logger_Thread::event_count,now]] < 1500)
            or (I[[Event_Logger_Thread::event_count,now]] = 1500) >>
``` -/
theorem received_serban : holds (cond% << received_serban :  :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (I[[iPCA_Properties::Event_Log_Size,now]] = 1500))
    implies
    (((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = true)
    implies
    ((I[[Event_Logger_Thread::event_count,now]] < 1500) or (I[[Event_Logger_Thread::event_count,now]] = 1500))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- event_count is an integer, at most 1500:  it is less, or 1500
  obtain ⟨-, ⟨m, n, hm, hn, hmn⟩, -, -, hN⟩ := hA
  obtain ⟨-, -, hle, -⟩ := hP
  unfold IsInt at hm hn
  have hm0 : (0 : ℤ) = m := ofInt_injective hm
  have hle' : n.toNat ≤ 1500 := le_of_eq_of_le ((congrArg valNat hn).trans (valNat_ofInt n)).symm
    (le_of_le_of_eq hle ((congrArg valNat hN).trans (valNat_ofInt 1500)))
  rcases lt_or_eq_of_le (show n ≤ 1500 by omega) with h | h
  · exact Or.inl (hn.symm ▸ (intLt_ofInt.mpr h : IntLt (ofInt n) (ofInt 1500)))
  · exact Or.inr (hn.trans (congrArg ofInt h))

/-- Event_Logger_Thread.i: <<M(powerOn) and x>> -> <<M(run)>> for elt0: powerOn-[x]->run{}

`P implies Q` at every instant `now`.

```
P [1263] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false >>
S [1284] ->
Q [1269] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false >>
``` -/
theorem elt0 : holds (cond% << elt0 :  :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (I[[iPCA_Properties::Event_Log_Size,now]] = 1500))
    implies
    (((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = false)
    implies
    ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = false)) >>) := by
  po_tauto

/-- Event_Logger_Thread.i: <<P>> -> <<R>> for input on port log_event (Accept) in elt1.1

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::elt1.1
By: Accept
P [1269] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false)
            and (log_event@now and (exists v~Item that
                                      v in I[[log_event::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(run) ., now are
                   not ((log_event@u and (exists v~Item that
                                            v in I[[log_event::incomingBuffer::elements,u]]))
                                                or (get_event_log@u and (exists v~Item that
                                                      v in
                                                  I[[get_event_log::incomingBuffer::elements,u]]))))
                                                          >>
S [1293] ->
Q [1294] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
            and (size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]))
            and (valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]]))
            and log_event@now >>
``` -/
theorem «elt1.1.1» : holds (cond% << elt1_1_1 : get_event_log,log_event,run~Occurrence :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (I[[iPCA_Properties::Event_Log_Size,now]] = 1500))
    implies
    ((((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = false) and (log_event@now
      and (exists v~Item that v in I[[log_event::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(run) ., now are not ((log_event@u
      and (exists v~Item that v in I[[log_event::incomingBuffer::elements,u]]))
      or (get_event_log@u and (exists v~Item that v in I[[get_event_log::incomingBuffer::elements,u]])))))
    implies
    ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and (size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]))
      and (valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]))
      and log_event@now)) >>) := by
  po_tauto

/-- Event_Logger_Thread.i: <<R and V(log_event)>> -> <<Q>> for input on port log_event (Accept) in elt1.1

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::elt1.1
By: Accept
P [1294] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and (size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]))
                and (valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])) and log_event@now)
            and (I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]) >>
S [1293] ->
Q [1294] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and log_event@now
                and I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])
            and (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])) >>
``` -/
theorem «elt1.1.2» : holds (cond% << elt1_1_2 : log_event~Occurrence :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (I[[iPCA_Properties::Event_Log_Size,now]] = 1500))
    implies
    ((((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and (size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]))
      and (valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]))
      and log_event@now) and (I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]))
    implies
    (((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and log_event@now and I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])
      and ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
      I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])))) >>) := by
  po_tauto

/-- Event_Logger_Thread.i: <<P>> -> <<Q[an_event := log_event.itm.value]>> for assignment (Assignment, wp) in elt1.2

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::elt1.2
By: Assignment
P [1294] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and log_event@now
                and I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])
            and (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])) >>
S [1299] ->
Q [1304] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] >>
``` -/
theorem «elt1.2.1» : holds (cond% << elt1_2_1 : log_event~Occurrence :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (I[[iPCA_Properties::Event_Log_Size,now]] = 1500))
    implies
    ((((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and log_event@now and I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])
      and ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
      I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])))
    implies
    ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])) >>) := by
  po_tauto

/-- Event_Logger_Thread.i: <<P>> -> <<Q[pending := true]>> for assignment (Assignment, wp) in elt1.3

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::elt1.3
By: Assignment
P [1304] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::an_event,now]] =
                I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] >>
S [1309] ->
Q [1310] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and true = true >>
``` -/
theorem «elt1.3.1» : holds (cond% << elt1_3_1 :  :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (I[[iPCA_Properties::Event_Log_Size,now]] = 1500))
    implies
    (((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::an_event,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]])
    implies
    ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and true = true)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1, hP.2.1, hP.2.2.1, rfl⟩

/-- Event_Logger_Thread.i: <<P>> -> <<Q[log := (log, an_event)]>> for assignment (Assignment, wp) in append.1

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::append.1
By: Assignment
P [1275] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = true)
            and (I[[Event_Logger_Thread::event_count,now]] < 1500) >>
S [1324] ->
Q [1325] << (forall k~Nat in 1 .. (valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) are
               (if (k) = size(I[[Event_Logger_Thread::log,now]]) + 1
                   then I[[Event_Logger_Thread::an_event,now]]
                   else I[[Event_Logger_Thread::log,now]]#(k)) =
     I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]])
                   + k)) and (size(I[[Event_Logger_Thread::log,now]]) + 1) =
                   valNat(I[[Event_Logger_Thread::event_count,now]]) + 1
                   and valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 <=
                   valNat(I[[iPCA_Properties::Event_Log_Size,now]]) >>
``` -/
theorem «append.1.1» : holds (cond% << append_1_1 :  :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (I[[iPCA_Properties::Event_Log_Size,now]] = 1500))
    implies
    ((((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = true) and (I[[Event_Logger_Thread::event_count,now]] < 1500))
    implies
    ((forall k~Nat in 1 .. (valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) are
      (if (k) = size(I[[Event_Logger_Thread::log,now]]) + 1 then I[[Event_Logger_Thread::an_event,now]]
      else I[[Event_Logger_Thread::log,now]]#(k)) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and (size(I[[Event_Logger_Thread::log,now]]) + 1) = valNat(I[[Event_Logger_Thread::event_count,now]]) + 1
      and valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨hNext, ⟨m, n, hm, hn, hmn⟩, -, -, hN⟩ := hA
  obtain ⟨⟨hE, hs, hle, hp⟩, hG⟩ := hP
  unfold IsInt at hm hn
  have hm0 : (0 : ℤ) = m := ofInt_injective hm
  have hcn := (congrArg valNat hn).trans (valNat_ofInt n)
  have hN' : _ = (1500 : ℕ) := (congrArg valNat hN).trans (valNat_ofInt 1500)
  have hlt : n < 1500 := intLt_ofInt.mp (hn ▸ hG : IntLt (ofInt n) (ofInt 1500))
  refine ⟨fun k hk => ?_, congrArg (· + 1) hs, ?_⟩
  · rcases Nat.eq_or_lt_of_le hk.2 with h | h
    · -- the record added is the next event received
      refine (ite_eq_left (h.trans (congrArg (· + 1) hs).symm)).trans ((hNext hp).symm.trans ?_)
      rw [h, Nat.add_assoc]
    · -- those before it are as they were
      exact (ite_eq_right fun h' => absurd (h'.trans (congrArg (· + 1) hs)) (Nat.ne_of_lt h)).trans
        (hE k ⟨hk.1, Nat.le_of_lt_succ h⟩)
  · exact le_of_eq_of_le (congrArg (· + 1) hcn) (le_of_le_of_eq (show n.toNat + 1 ≤ 1500 by omega) hN'.symm)

/-- Event_Logger_Thread.i: <<P>> -> <<Q[pending := false]>> for assignment (Assignment, wp) in append.2

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::append.2
By: Assignment
P [1325] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) + 1)
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) + 1
                and valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]]) >>
S [1329] ->
Q [1330] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) + 1)
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) + 1
                and valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and false = false >>
``` -/
theorem «append.2.1» : holds (cond% << append_2_1 :  :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (I[[iPCA_Properties::Event_Log_Size,now]] = 1500))
    implies
    (((forall k~Nat in 1 .. (valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) are
      I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) + 1
      and valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]))
    implies
    ((forall k~Nat in 1 .. (valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) are
      I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) + 1
      and valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and false = false)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1, hP.2.1, hP.2.2, rfl⟩

/-- Event_Logger_Thread.i: <<P>> -> <<Q[event_count := event_count + 1]>> for assignment (Assignment, wp) in append.3

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::append.3
By: Assignment
P [1330] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) + 1)
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) + 1
                and valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false >>
S [1335] ->
Q [1336] << (forall k~Nat in 1 .. valNat((I[[Event_Logger_Thread::event_count,now]] + 1)) are
               I[[Event_Logger_Thread::log,now]]#(k) =
     I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]])
                   + k)) and size(I[[Event_Logger_Thread::log,now]]) =
                   valNat((I[[Event_Logger_Thread::event_count,now]] + 1))
                   and valNat((I[[Event_Logger_Thread::event_count,now]] + 1)) <=
                   valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                   and I[[Event_Logger_Thread::pending,now]] = false >>
``` -/
theorem «append.3.1» : holds (cond% << append_3_1 :  :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (I[[iPCA_Properties::Event_Log_Size,now]] = 1500))
    implies
    (((forall k~Nat in 1 .. (valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) are
      I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) + 1
      and valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = false)
    implies
    ((forall k~Nat in 1 .. valNat((I[[Event_Logger_Thread::event_count,now]] + 1)) are
      I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat((I[[Event_Logger_Thread::event_count,now]] + 1))
      and valNat((I[[Event_Logger_Thread::event_count,now]] + 1)) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = false)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨-, ⟨m, n, hm, hn, hmn⟩, -⟩ := hA
  obtain ⟨hE, hs, hle, hp⟩ := hP
  unfold IsInt at hm hn
  have hm0 : (0 : ℤ) = m := ofInt_injective hm
  have hc1 : valNat (_ + 1) = valNat _ + 1 := (congrArg (fun a => valNat (a + 1)) hn).trans
    (((congrArg valNat (ofInt_add n 1)).trans (valNat_ofInt _)).trans
      ((show (n + 1).toNat = n.toNat + 1 by omega).trans
        (congrArg (· + 1) ((congrArg valNat hn).trans (valNat_ofInt n)).symm)))
  exact ⟨fun k hk => hE k ⟨hk.1, le_of_le_of_eq hk.2 hc1⟩, hs.trans hc1.symm, le_of_eq_of_le hc1 hle, hp⟩

/-- Event_Logger_Thread.i: <<P>> -> <<Q[log := (tail(log), an_event)]>> for assignment (Assignment, wp) in overwrite.1

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::overwrite.1
By: Assignment
P [1275] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = true)
            and (I[[Event_Logger_Thread::event_count,now]] = 1500) >>
S [1350] ->
Q [1351] << (forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
               (if (k) = (size(I[[Event_Logger_Thread::log,now]]) - 1) + 1
                   then I[[Event_Logger_Thread::an_event,now]]
                   else I[[Event_Logger_Thread::log,now]]#((k) + 1)) =
     I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]])
                   + 1 + k)) and ((size(I[[Event_Logger_Thread::log,now]]) - 1) + 1) =
                   valNat(I[[Event_Logger_Thread::event_count,now]])
                   and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                   valNat(I[[iPCA_Properties::Event_Log_Size,now]]) >>
``` -/
theorem «overwrite.1.1» : holds (cond% << overwrite_1_1 :  :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (I[[iPCA_Properties::Event_Log_Size,now]] = 1500))
    implies
    ((((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = true) and (I[[Event_Logger_Thread::event_count,now]] = 1500))
    implies
    ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
      (if (k) = (size(I[[Event_Logger_Thread::log,now]]) - 1) + 1 then I[[Event_Logger_Thread::an_event,now]]
      else I[[Event_Logger_Thread::log,now]]#((k) + 1)) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + 1 + k))
      and ((size(I[[Event_Logger_Thread::log,now]]) - 1) + 1) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨hNext, -, -, -, hN⟩ := hA
  obtain ⟨⟨hE, hs, hle, hp⟩, hG⟩ := hP
  have hc : _ = (1500 : ℕ) := (congrArg valNat hG).trans (valNat_ofInt 1500)
  have hs1 := (Nat.sub_add_cancel (le_of_le_of_eq (show 1 ≤ 1500 by norm_num) (hs.trans hc).symm)).trans hs
  refine ⟨fun k hk => ?_, hs1, hle⟩
  rcases Nat.eq_or_lt_of_le hk.2 with h | h
  · -- the last is the next event received
    refine (ite_eq_left (h.trans hs1.symm)).trans ((hNext hp).symm.trans ?_)
    rw [h, Nat.add_right_comm]
  · -- the others are the log's from its second, the oldest left out
    refine (ite_eq_right fun h' => absurd (h'.trans hs1) (Nat.ne_of_lt h)).trans
      ((hE (k + 1) ⟨Nat.le_add_left 1 k, h⟩).trans ?_)
    rw [Nat.add_assoc, Nat.add_comm 1 k]

/-- Event_Logger_Thread.i: <<P>> -> <<Q[pending := false]>> for assignment (Assignment, wp) in overwrite.2

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::overwrite.2
By: Assignment
P [1351] << ELT_NEXT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]]) >>
S [1355] ->
Q [1356] << ELT_NEXT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and false = false >>
``` -/
theorem «overwrite.2.1» : holds (cond% << overwrite_2_1 :  :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (I[[iPCA_Properties::Event_Log_Size,now]] = 1500))
    implies
    (((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + 1 + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]]))
    implies
    ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + 1 + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and false = false)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact ⟨hP.1, hP.2.1, hP.2.2, rfl⟩

/-- Event_Logger_Thread.i: <<P>> -> <<Q[overwritten := overwritten + 1]>> for assignment (Assignment, wp) in overwrite.3

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::overwrite.3
By: Assignment
P [1356] << ELT_NEXT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false >>
S [1361] ->
Q [1362] << (forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
               I[[Event_Logger_Thread::log,now]]#(k) =
     I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat((I[[Event_Logger_Thread::overwritten,now]]
                   + 1)) + k)) and size(I[[Event_Logger_Thread::log,now]]) =
                   valNat(I[[Event_Logger_Thread::event_count,now]])
                   and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                   valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                   and I[[Event_Logger_Thread::pending,now]] = false >>
``` -/
theorem «overwrite.3.1» : holds (cond% << overwrite_3_1 :  :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (I[[iPCA_Properties::Event_Log_Size,now]] = 1500))
    implies
    (((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + 1 + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = false)
    implies
    ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat((I[[Event_Logger_Thread::overwritten,now]] + 1)) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = false)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨-, -, ⟨m, n, hm, hn, hmn⟩, -⟩ := hA
  obtain ⟨hE, hs, hle, hp⟩ := hP
  unfold IsInt at hm hn
  have hm0 : (0 : ℤ) = m := ofInt_injective hm
  have ho1 : valNat (_ + 1) = valNat _ + 1 := (congrArg (fun a => valNat (a + 1)) hn).trans
    (((congrArg valNat (ofInt_add n 1)).trans (valNat_ofInt _)).trans
      ((show (n + 1).toNat = n.toNat + 1 by omega).trans
        (congrArg (· + 1) ((congrArg valNat hn).trans (valNat_ofInt n)).symm)))
  refine ⟨fun k hk => (hE k hk).trans ?_, hs, hle, hp⟩
  rw [ho1]

/-- Event_Logger_Thread.i: <<P>> -> <<Q>> for input on port get_event_log (Accept) in elt2.1

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::elt2.1
By: Accept
P [1269] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false)
            and (get_event_log@now and (exists v~Item that
                                          v in I[[get_event_log::incomingBuffer::elements,now]]))
            and (forall u~Instant in birth(run) ., now are
                   not ((log_event@u and (exists v~Item that
                                            v in I[[log_event::incomingBuffer::elements,u]]))
                                                or (get_event_log@u and (exists v~Item that
                                                      v in
                                                  I[[get_event_log::incomingBuffer::elements,u]]))))
                                                          >>
S [1376] ->
Q [1377] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false and get_event_log@now)
            and (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false) >>
``` -/
theorem «elt2.1.1» : holds (cond% << elt2_1_1 : get_event_log,log_event,run~Occurrence :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (I[[iPCA_Properties::Event_Log_Size,now]] = 1500))
    implies
    ((((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = false) and (get_event_log@now
      and (exists v~Item that v in I[[get_event_log::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(run) ., now are not ((log_event@u
      and (exists v~Item that v in I[[log_event::incomingBuffer::elements,u]]))
      or (get_event_log@u and (exists v~Item that v in I[[get_event_log::incomingBuffer::elements,u]])))))
    implies
    (((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = false and get_event_log@now)
      and ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
      I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = false))) >>) := by
  po_tauto

/-- Event_Logger_Thread.i: <<P>> -> <<Q[the_event_log.itm.value.records := log]>> for assignment (Assignment, wp) in elt2.2

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::elt2.2
By: Assignment
P [1377] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false and get_event_log@now)
            and (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false) >>
S [1383] ->
Q [1389] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false
                and (forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
                       I[[Event_Logger_Thread::log,now]]#(k) =
     I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]])
                           + k)) >>
``` -/
theorem «elt2.2.1» : holds (cond% << elt2_2_1 : get_event_log~Occurrence :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (I[[iPCA_Properties::Event_Log_Size,now]] = 1500))
    implies
    ((((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = false and get_event_log@now)
      and ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
      I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = false))
    implies
    ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = false and (forall k~Nat in 1 ..
      valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k)))) >>) := by
  po_tauto

/-- Event_Logger_Thread.i: <<P>> -> <<M(the_event_log)>> for output on event port the_event_log (SendEventPort) in elt2.3

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::elt2.3
By: SendEventPort
P [1389] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false
                and (forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
                       I[[the_event_log::itm::value::records,now]]#(k) =
     I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]])
                           + k)) >>
S [1397] ->
Q [1207] << forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
              I[[the_event_log::itm::value::records,now]]#(k) =
     I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]])
                  + k) >>
``` -/
theorem «elt2.3.1» : holds (cond% << elt2_3_1 :  :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (I[[iPCA_Properties::Event_Log_Size,now]] = 1500))
    implies
    (((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = false and (forall k~Nat in 1 ..
      valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[the_event_log::itm::value::records,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k)))
    implies
    (forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
      I[[the_event_log::itm::value::records,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))) >>) := by
  po_tauto

/-- Event_Logger_Thread.i: <<P and the_event_log@now and Occurs(the_event_log,now)>> -> <<Q>> for output on event port the_event_log (SendEventPort) in elt2.3

`P implies Q` at every instant `now`.

```
From: Event_Logger_Thread.i::elt2.3
By: SendEventPort
P [1389] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false
                and (forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
                       I[[the_event_log::itm::value::records,now]]#(k) =
     I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]])
                           + k)))
            and the_event_log@now
            and Occurs(the_event_log,now) >>
S [1397] ->
Q [1398] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false >>
``` -/
theorem «elt2.3.2» : holds (cond% << elt2_3_2 : the_event_log~Occurrence :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (I[[iPCA_Properties::Event_Log_Size,now]] = 1500))
    implies
    ((((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k)
      = I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = false and (forall k~Nat in 1 ..
      valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[the_event_log::itm::value::records,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k)))
      and the_event_log@now and Occurs(the_event_log,now))
    implies
    ((forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are I[[Event_Logger_Thread::log,now]]#(k) =
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) + k))
      and size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]])
      and valNat(I[[Event_Logger_Thread::event_count,now]]) <= valNat(I[[iPCA_Properties::Event_Log_Size,now]])
      and I[[Event_Logger_Thread::pending,now]] = false)) >>) := by
  po_tauto

end EL_2.Event_Logger_Thread.i
