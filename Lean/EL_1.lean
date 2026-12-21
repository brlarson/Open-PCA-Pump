import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# EL_1:  EL_0.po with successions reduced

Generated from `EL_1.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace EL_1.Event_Logger_Thread.i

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

/-! ### Event_Logger_Thread.i::elt1.1

Event_Logger_Thread.i: <<P>> S1 <<Q1 and P2>> in sequential composition for elt1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Event_Logger_Thread.i::elt1
By: reduce succession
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
S [1128] accept AadlEvent via log_event
Q [1129] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and log_event@now
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]))
            and (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])) >>
```

Reduced in `EL_2` (its obligations derived from `Event_Logger_Thread.i::elt1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `EL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Event_Logger_Thread.i::elt1.2

Event_Logger_Thread.i: <<Q1 and P2>> S2 <<Q2>> in sequential composition for elt1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Event_Logger_Thread.i::elt1
By: reduce succession
P [1129] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and log_event@now
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]))
            and (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])) >>
S [1132] assign an_event := log_event.itm.value
Q [1136] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and I[[Event_Logger_Thread::an_event,now]] =
                I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) >>
```

Reduced in `EL_2` (its obligations derived from `Event_Logger_Thread.i::elt1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `EL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Event_Logger_Thread.i::elt1.3

Event_Logger_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for elt1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Event_Logger_Thread.i::elt1
By: reduce succession
P [1136] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and I[[Event_Logger_Thread::an_event,now]] =
                I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) >>
S [1141] assign event_count := event_count + 1
Q [1142] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) - 1)
                and I[[Event_Logger_Thread::an_event,now]] =
                I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) - 1
                and 1 <= valNat(I[[Event_Logger_Thread::event_count,now]]) >>
```

Reduced in `EL_2` (its obligations derived from `Event_Logger_Thread.i::elt1.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `EL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Event_Logger_Thread.i::elt1.4

Event_Logger_Thread.i: <<Q3>> S4 <<Q4>> in sequential composition for elt1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Event_Logger_Thread.i::elt1
By: reduce succession
P [1142] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) - 1)
                and I[[Event_Logger_Thread::an_event,now]] =
                I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) - 1
                and 1 <= valNat(I[[Event_Logger_Thread::event_count,now]]) >>
S [1148] assign log := (log, an_event)
Q [1149] << I[[Event_Logger_Thread::log,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]])) =
                I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] and AXIOM_NER()
                and ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) - 1)
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) >>
```

Reduced in `EL_2` (its obligations derived from `Event_Logger_Thread.i::elt1.4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `EL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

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

/-! ### Event_Logger_Thread.i::elt2.1

Event_Logger_Thread.i: <<P>> S1 <<Q1 and P2>> in sequential composition for elt2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Event_Logger_Thread.i::elt2
By: reduce succession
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
S [1163] accept AadlEvent via get_event_log
Q [1164] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and get_event_log@now
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]))
            and (AXIOM_LOG() and ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])) >>
```

Reduced in `EL_2` (its obligations derived from `Event_Logger_Thread.i::elt2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `EL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Event_Logger_Thread.i::elt2.2

Event_Logger_Thread.i: <<Q1 and P2>> S2 <<Q2>> in sequential composition for elt2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Event_Logger_Thread.i::elt2
By: reduce succession
P [1164] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and get_event_log@now
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]))
            and (AXIOM_LOG() and ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])) >>
S [1167] assign the_event_log.itm.value := new iPCA_Types::EventLog(log)
Q [1171] << AXIOM_LOG() and ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and I[[the_event_log::itm::value::records,now]] =
                I[[iPCA_Assertions::EVENT_LOG::records,now]] >>
```

Reduced in `EL_2` (its obligations derived from `Event_Logger_Thread.i::elt2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `EL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Event_Logger_Thread.i::elt2.3

Event_Logger_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for elt2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Event_Logger_Thread.i::elt2
By: reduce succession
P [1171] << AXIOM_LOG() and ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and I[[the_event_log::itm::value::records,now]] =
                I[[iPCA_Assertions::EVENT_LOG::records,now]] >>
S [1176] send the_event_log.itm via the_event_log
Q [1177] << AXIOM_LOG() and ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) >>
```

Reduced in `EL_2` (its obligations derived from `Event_Logger_Thread.i::elt2.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `EL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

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

end EL_1.Event_Logger_Thread.i
