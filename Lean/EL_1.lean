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
P [1293] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false >>
S [1292] ->
Q [1256] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) >>
``` -/
theorem run_invariant : holds (cond% << run_invariant : log_event~Occurrence :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (log_event@now implies (I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]))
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
P [1299] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = true >>
S [1298] ->
Q [1343] << (I[[Event_Logger_Thread::event_count,now]] < 1500)
            or (I[[Event_Logger_Thread::event_count,now]] = 1500) >>
``` -/
theorem received_serban : holds (cond% << received_serban : log_event~Occurrence :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (log_event@now implies (I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]))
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
  obtain ⟨-, ⟨m, n, hm, hn, hmn⟩, -, -, -, hN⟩ := hA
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
P [1287] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false >>
S [1308] ->
Q [1293] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false >>
``` -/
theorem elt0 : holds (cond% << elt0 : log_event~Occurrence :
    (((I[[Event_Logger_Thread::pending,now]] = true implies
      I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]]) +
      valNat(I[[Event_Logger_Thread::event_count,now]]) + 1) = I[[Event_Logger_Thread::an_event,now]]))
      and (0 <= I[[Event_Logger_Thread::event_count,now]]) and (0 <= I[[Event_Logger_Thread::overwritten,now]])
      and (I[[Event_Logger_Thread::pending,now]] = true or I[[Event_Logger_Thread::pending,now]] = false)
      and (log_event@now implies (I[[log_event::itm::value,now]] = I[[iPCA_Assertions::NEW_EVENT_RECORD,now]]))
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

/-! ### Event_Logger_Thread.i::elt1.1

Event_Logger_Thread.i: <<P>> S1 <<Q1 and P2>> in sequential composition for elt1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Event_Logger_Thread.i::elt1
By: reduce succession
P [1293] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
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
S [1317] accept AadlEvent via log_event
Q [1318] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and log_event@now)
            and (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])) >>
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
P [1318] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]]) and log_event@now)
            and (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])) >>
S [1323] assign an_event := log_event.itm.value
Q [1328] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::an_event,now]] =
                I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] >>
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
P [1328] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::an_event,now]] =
                I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] >>
S [1333] assign pending := true
Q [1334] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = true >>
```

Reduced in `EL_2` (its obligations derived from `Event_Logger_Thread.i::elt1.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `EL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Event_Logger_Thread.i::append.1

Event_Logger_Thread.i: <<P>> S1 <<Q1>> in sequential composition for append

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Event_Logger_Thread.i::append
By: reduce succession
P [1299] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = true)
            and (I[[Event_Logger_Thread::event_count,now]] < 1500) >>
S [1348] assign log := (log, an_event)
Q [1349] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) + 1)
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) + 1
                and valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]]) >>
```

Reduced in `EL_2` (its obligations derived from `Event_Logger_Thread.i::append.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `EL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Event_Logger_Thread.i::append.2

Event_Logger_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for append

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Event_Logger_Thread.i::append
By: reduce succession
P [1349] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) + 1)
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) + 1
                and valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]]) >>
S [1353] assign pending := false
Q [1354] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) + 1)
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) + 1
                and valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false >>
```

Reduced in `EL_2` (its obligations derived from `Event_Logger_Thread.i::append.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `EL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Event_Logger_Thread.i::append.3

Event_Logger_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for append

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Event_Logger_Thread.i::append
By: reduce succession
P [1354] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) + 1)
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) + 1
                and valNat(I[[Event_Logger_Thread::event_count,now]]) + 1 <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false >>
S [1359] assign event_count := event_count + 1
Q [1360] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false >>
```

Reduced in `EL_2` (its obligations derived from `Event_Logger_Thread.i::append.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `EL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Event_Logger_Thread.i::overwrite.1

Event_Logger_Thread.i: <<P>> S1 <<Q1>> in sequential composition for overwrite

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Event_Logger_Thread.i::overwrite
By: reduce succession
P [1299] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = true)
            and (I[[Event_Logger_Thread::event_count,now]] = 1500) >>
S [1374] assign log := (tail(log), an_event)
Q [1375] << ELT_NEXT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]]) >>
```

Reduced in `EL_2` (its obligations derived from `Event_Logger_Thread.i::overwrite.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `EL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Event_Logger_Thread.i::overwrite.2

Event_Logger_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for overwrite

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Event_Logger_Thread.i::overwrite
By: reduce succession
P [1375] << ELT_NEXT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]]) >>
S [1379] assign pending := false
Q [1380] << ELT_NEXT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false >>
```

Reduced in `EL_2` (its obligations derived from `Event_Logger_Thread.i::overwrite.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `EL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Event_Logger_Thread.i::overwrite.3

Event_Logger_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for overwrite

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Event_Logger_Thread.i::overwrite
By: reduce succession
P [1380] << ELT_NEXT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false >>
S [1385] assign overwritten := overwritten + 1
Q [1386] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false >>
```

Reduced in `EL_2` (its obligations derived from `Event_Logger_Thread.i::overwrite.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `EL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Event_Logger_Thread.i::elt2.1

Event_Logger_Thread.i: <<P>> S1 <<Q1 and P2>> in sequential composition for elt2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Event_Logger_Thread.i::elt2
By: reduce succession
P [1293] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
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
S [1400] accept AadlEvent via get_event_log
Q [1401] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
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
P [1401] << (ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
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
S [1407] assign the_event_log.itm.value := new iPCA_Types::EventLog(log)
Q [1413] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false
                and (forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
                       I[[the_event_log::itm::value::records,now]]#(k) =
     I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]])
                           + k)) >>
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
P [1413] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false
                and (forall k~Nat in 1 .. valNat(I[[Event_Logger_Thread::event_count,now]]) are
                       I[[the_event_log::itm::value::records,now]]#(k) =
     I[[iPCA_Assertions::EVENT_LOG::records,now]]#(valNat(I[[Event_Logger_Thread::overwritten,now]])
                           + k)) >>
S [1421] send the_event_log.itm via the_event_log
Q [1422] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]])
                and valNat(I[[Event_Logger_Thread::event_count,now]]) <=
                valNat(I[[iPCA_Properties::Event_Log_Size,now]])
                and I[[Event_Logger_Thread::pending,now]] = false >>
```

Reduced in `EL_2` (its obligations derived from `Event_Logger_Thread.i::elt2.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `EL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end EL_1.Event_Logger_Thread.i
