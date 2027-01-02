import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# DL_1:  DL_0.po with successions reduced

Generated from `DL_1.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace DL_1.Drug_Library_Thread.i

/-- Drug_Library_Thread.i: <<M(wait)>> -> <<I>> from invariant I when complete state wait has Assertion <<M(wait)>> in its definition.

`P implies Q` at every instant `now`.

```
P [186] << not (exists v~Item that
                  v in I[[Drug_Library_Thread::dl,now]]) >>
S [185] ->
Q [142] << DLL() or not (exists v~Item that
                           v in I[[Drug_Library_Thread::dl,now]]) >>
``` -/
theorem wait_invariant : holds (cond% << wait_invariant : load_drug_library,get_drug_record~Occurrence :
    (((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      implies (forall j~Nat are I[[Drug_Library_Thread::dl::records::code,now]]#(j) =
      I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j)))
      and ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))
      implies I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true) and (0 <= I[[Drug_Library_Thread::dc,now]])
      and (0 <= I[[Drug_Library_Thread::k,now]]) and (load_drug_library@now
      implies (I[[load_drug_library::itm::value,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]))
      and (get_drug_record@now implies (I[[get_drug_record::itm::value,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]))
      and (I[[iPCA_Properties::Drug_Library_Size,now]] = 500))
    implies
    ((not (exists v~Item that v in I[[Drug_Library_Thread::dl,now]]))
    implies
    ((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      or not (exists v~Item that v in I[[Drug_Library_Thread::dl,now]]))) >>) := by
  po_tauto

/-- Drug_Library_Thread.i: <<M(run)>> -> <<I>> from invariant I when complete state run has Assertion <<M(run)>> in its definition.

`P implies Q` at every instant `now`.

```
P [189] << DLL() >>
S [188] ->
Q [142] << DLL() or not (exists v~Item that
                           v in I[[Drug_Library_Thread::dl,now]]) >>
``` -/
theorem run_invariant : holds (cond% << run_invariant : load_drug_library,get_drug_record~Occurrence :
    (((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      implies (forall j~Nat are I[[Drug_Library_Thread::dl::records::code,now]]#(j) =
      I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j)))
      and ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))
      implies I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true) and (0 <= I[[Drug_Library_Thread::dc,now]])
      and (0 <= I[[Drug_Library_Thread::k,now]]) and (load_drug_library@now
      implies (I[[load_drug_library::itm::value,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]))
      and (get_drug_record@now implies (I[[get_drug_record::itm::value,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]))
      and (I[[iPCA_Properties::Drug_Library_Size,now]] = 500))
    implies
    (((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]))
    implies
    ((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      or not (exists v~Item that v in I[[Drug_Library_Thread::dl,now]]))) >>) := by
  po_tauto

/-- Drug_Library_Thread.i: <<M(powerOn) and x>> -> <<M(wait)>> for dlt0: powerOn-[x]->wait{}

`P implies Q` at every instant `now`.

```
P [183] << not (exists v~Item that
                  v in I[[Drug_Library_Thread::dl,now]]) >>
S [194] ->
Q [186] << not (exists v~Item that
                  v in I[[Drug_Library_Thread::dl,now]]) >>
``` -/
theorem dlt0 : holds (cond% << dlt0 : load_drug_library,get_drug_record~Occurrence :
    (((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      implies (forall j~Nat are I[[Drug_Library_Thread::dl::records::code,now]]#(j) =
      I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j)))
      and ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))
      implies I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true) and (0 <= I[[Drug_Library_Thread::dc,now]])
      and (0 <= I[[Drug_Library_Thread::k,now]]) and (load_drug_library@now
      implies (I[[load_drug_library::itm::value,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]))
      and (get_drug_record@now implies (I[[get_drug_record::itm::value,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]))
      and (I[[iPCA_Properties::Drug_Library_Size,now]] = 500))
    implies
    ((not (exists v~Item that v in I[[Drug_Library_Thread::dl,now]]))
    implies
    (not (exists v~Item that v in I[[Drug_Library_Thread::dl,now]]))) >>) := by
  po_tauto

/-! ### Drug_Library_Thread.i::dlt1.1

Drug_Library_Thread.i: <<P>> S1 <<Q1>> in sequential composition for dlt1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Drug_Library_Thread.i::dlt1
By: reduce succession
P [186] << (not (exists v~Item that
                   v in I[[Drug_Library_Thread::dl,now]]))
           and (load_drug_library@now and (exists v~Item that
                                             v in
                                              I[[load_drug_library::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(wait) ., now are
                  not (load_drug_library@u and (exists v~Item that
                                                  v in
                                               I[[load_drug_library::incomingBuffer::elements,u]])))
                                                      >>
S [203] accept AadlEvent via load_drug_library
Q [204] << not (exists v~Item that
                  v in I[[Drug_Library_Thread::dl,now]]) and load_drug_library@now >>
```

Reduced in `DL_2` (its obligations derived from `Drug_Library_Thread.i::dlt1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `DL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Drug_Library_Thread.i::dlt1.2

Drug_Library_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for dlt1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Drug_Library_Thread.i::dlt1
By: reduce succession
P [204] << not (exists v~Item that
                  v in I[[Drug_Library_Thread::dl,now]]) and load_drug_library@now >>
S [207] assign dl := load_drug_library.itm.value
Q [189] << DLL() >>
```

Reduced in `DL_2` (its obligations derived from `Drug_Library_Thread.i::dlt1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `DL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Drug_Library_Thread.i::dlt2.1

Drug_Library_Thread.i: <<P>> S1 <<Q1>> in sequential composition for dlt2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Drug_Library_Thread.i::dlt2
By: reduce succession
P [189] << DLL()
           and (load_drug_library@now and (exists v~Item that
                                             v in
                                              I[[load_drug_library::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(run) ., now are
                  not ((load_drug_library@u and (exists v~Item that
                        v in I[[load_drug_library::incomingBuffer::elements,u]]))
                            or (get_drug_record@u and (exists v~Item that
                                  v in I[[get_drug_record::incomingBuffer::elements,u]]))
                                      or (quit@u and (exists v~Item that
                                            v in I[[quit::incomingBuffer::elements,u]])))) >>
S [217] accept AadlEvent via load_drug_library
Q [218] << DLL() and load_drug_library@now >>
```

Reduced in `DL_2` (its obligations derived from `Drug_Library_Thread.i::dlt2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `DL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Drug_Library_Thread.i::dlt2.2

Drug_Library_Thread.i: <<Q1>> S2 <<Q>> in sequential composition for dlt2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Drug_Library_Thread.i::dlt2
By: reduce succession
P [218] << DLL() and load_drug_library@now >>
S [219] assign dl := load_drug_library.itm.value
Q [189] << DLL() >>
```

Reduced in `DL_2` (its obligations derived from `Drug_Library_Thread.i::dlt2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `DL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Drug_Library_Thread.i::dlt3.1

Drug_Library_Thread.i: <<P>> S1 <<Q1 and P2>> in sequential composition for dlt3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Drug_Library_Thread.i::dlt3
By: reduce succession
P [189] << DLL()
           and (get_drug_record@now and (exists v~Item that
                                           v in I[[get_drug_record::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(run) ., now are
                  not ((load_drug_library@u and (exists v~Item that
                        v in I[[load_drug_library::incomingBuffer::elements,u]]))
                            or (get_drug_record@u and (exists v~Item that
                                  v in I[[get_drug_record::incomingBuffer::elements,u]]))
                                      or (quit@u and (exists v~Item that
                                            v in I[[quit::incomingBuffer::elements,u]])))) >>
S [229] accept AadlEvent via get_drug_record
Q [230] << (DLL() and get_drug_record@now)
           and DLL() >>
```

Reduced in `DL_2` (its obligations derived from `Drug_Library_Thread.i::dlt3.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `DL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Drug_Library_Thread.i::dlt3.2

Drug_Library_Thread.i: <<Q1 and P2>> S2 <<Q2>> in sequential composition for dlt3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Drug_Library_Thread.i::dlt3
By: reduce succession
P [230] << (DLL() and get_drug_record@now)
           and DLL() >>
S [232] assign dc := get_drug_record.itm.value
Q [234] << I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] and DLL() >>
```

Reduced in `DL_2` (its obligations derived from `Drug_Library_Thread.i::dlt3.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `DL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Drug_Library_Thread.i::dlt3.3

Drug_Library_Thread.i: <<Q2>> S3 <<Q3>> in sequential composition for dlt3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Drug_Library_Thread.i::dlt3
By: reduce succession
P [234] << I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] and DLL() >>
S [236] assign k := 0
Q [237] << I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] and DLL()
               and I[[Drug_Library_Thread::k,now]] = 0 >>
```

Reduced in `DL_2` (its obligations derived from `Drug_Library_Thread.i::dlt3.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `DL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Drug_Library_Thread.i: <<P>> -> <<I>> for while (WhileLoop) in dlt3.4

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt3.4
By: reduce while
P [237] << I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] and DLL()
               and I[[Drug_Library_Thread::k,now]] = 0 >>
S [241] ->
Q [243] << INVW() and valNat(I[[Drug_Library_Thread::k,now]]) <=
               valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) >>
``` -/
theorem «dlt3.4.1» : holds (cond% << dlt3_4_1 : load_drug_library,get_drug_record~Occurrence :
    (((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      implies (forall j~Nat are I[[Drug_Library_Thread::dl::records::code,now]]#(j) =
      I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j)))
      and ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))
      implies I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true) and (0 <= I[[Drug_Library_Thread::dc,now]])
      and (0 <= I[[Drug_Library_Thread::k,now]]) and (load_drug_library@now
      implies (I[[load_drug_library::itm::value,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]))
      and (get_drug_record@now implies (I[[get_drug_record::itm::value,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]))
      and (I[[iPCA_Properties::Drug_Library_Size,now]] = 500))
    implies
    ((I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]
      and (I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and I[[Drug_Library_Thread::k,now]] = 0)
    implies
    ((I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]
      and (I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and (not (exists j~Nat that j < valNat(I[[Drug_Library_Thread::k,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]])))
      and valNat(I[[Drug_Library_Thread::k,now]]) <= valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- k is 0:  NDF(0), no position before the first, holds of any library;  and 0 <= the size
  obtain ⟨hdc, hdl, hk⟩ := hP
  have hk' : _ = _ := hk
  have h0 : valNat (0 : Set Item) = 0 := by
    show valNat (ofInt 0) = 0
    rw [valNat_ofInt]; rfl
  refine ⟨⟨hdc, hdl, ?_⟩, ?_⟩
  · rintro ⟨j, hj, -⟩
    rw [hk', h0] at hj
    exact Nat.not_lt_zero j hj
  · show valNat _ ≤ valNat _
    rw [hk', h0]
    exact Nat.zero_le _

/-! ### Drug_Library_Thread.i::dlt3.4.2

Drug_Library_Thread.i: <<Pb>> S <<J>> for while (WhileLoop) in dlt3.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Drug_Library_Thread.i::dlt3.4
By: reduce while
P [243] << (INVW() and valNat(I[[Drug_Library_Thread::k,now]]) <=
               valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
           and ((not (I[[Drug_Library_Thread::dc,now]] =
            I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]])
               + 1))) and (500 - I[[Drug_Library_Thread::k,now]] > 0)) >>
S [251] assign k := k + 1
Q [243] << INVW() and valNat(I[[Drug_Library_Thread::k,now]]) <=
               valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) >>
```

Reduced in `DL_2` (its obligations derived from `Drug_Library_Thread.i::dlt3.4.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `DL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Drug_Library_Thread.i::dlt3.4.3

Drug_Library_Thread.i: <<Pb and V = V0>> S <<V < V0>> (Variant) for while (WhileLoop) in dlt3.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Drug_Library_Thread.i::dlt3.4
By: reduce while
P [243] << ((INVW() and valNat(I[[Drug_Library_Thread::k,now]]) <=
               valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
               and ((not (I[[Drug_Library_Thread::dc,now]] =
            I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]])
               + 1))) and (500 - I[[Drug_Library_Thread::k,now]] > 0)))
           and ((valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) -
               valNat(I[[Drug_Library_Thread::k,now]])) = V0) >>
S [251] assign k := k + 1
Q [248] << (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) -
               valNat(I[[Drug_Library_Thread::k,now]])) < V0 >>
```

Reduced in `DL_2` (its obligations derived from `Drug_Library_Thread.i::dlt3.4.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `DL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Drug_Library_Thread.i::dlt3.5.1.1

Drug_Library_Thread.i: <<P>> S1 <<Q1>> in sequential composition for dlt3.5.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Drug_Library_Thread.i::dlt3.5.1
By: reduce succession
P [243] << ((INVW() and valNat(I[[Drug_Library_Thread::k,now]]) <=
               valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
               and (not ((not (I[[Drug_Library_Thread::dc,now]] =
            I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]])
               + 1))) and (500 - I[[Drug_Library_Thread::k,now]] > 0))))
           and
           (I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]])
               + 1) = I[[Drug_Library_Thread::dc,now]]) >>
S [256] assign dr := dl.records#(k + 1)
Q [257] << DLL() and DRUG_RECORD_HAS_CODE() >>
```

Reduced in `DL_2` (its obligations derived from `Drug_Library_Thread.i::dlt3.5.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `DL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Drug_Library_Thread.i::dlt3.5.1.2

Drug_Library_Thread.i: <<Q1>> S2 <<Q2>> in sequential composition for dlt3.5.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Drug_Library_Thread.i::dlt3.5.1
By: reduce succession
P [257] << DLL() and DRUG_RECORD_HAS_CODE() >>
S [258] assign the_drug_record.itm.value := dr
Q [259] << DLL() and I[[the_drug_record::itm::value::code,now]] =
               I[[iPCA_Assertions::DRUG_CODE,now]] >>
```

Reduced in `DL_2` (its obligations derived from `Drug_Library_Thread.i::dlt3.5.1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `DL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Drug_Library_Thread.i::dlt3.5.1.3

Drug_Library_Thread.i: <<Q2>> S3 <<Q>> in sequential composition for dlt3.5.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Drug_Library_Thread.i::dlt3.5.1
By: reduce succession
P [259] << DLL() and I[[the_drug_record::itm::value::code,now]] =
               I[[iPCA_Assertions::DRUG_CODE,now]] >>
S [262] send the_drug_record.itm via the_drug_record
Q [189] << DLL() >>
```

Reduced in `DL_2` (its obligations derived from `Drug_Library_Thread.i::dlt3.5.1.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `DL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Drug_Library_Thread.i: <<P and B>> -> <<P1>> for if in dlt3.5.2

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt3.5.2
By: reduce if
P [243] << (((INVW() and valNat(I[[Drug_Library_Thread::k,now]]) <=
               valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
               and (not ((not (I[[Drug_Library_Thread::dc,now]] =
            I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]])
               + 1))) and (500 - I[[Drug_Library_Thread::k,now]] > 0))))
               and
               (not
           (I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]])
               + 1) = I[[Drug_Library_Thread::dc,now]])))
           and (500 - I[[Drug_Library_Thread::k,now]] <= 0) >>
S [265] ->
Q [266] << INVW() and valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) =
               valNat(I[[Drug_Library_Thread::k,now]]) >>
``` -/
theorem «dlt3.5.2.1» : holds (cond% << dlt3_5_2_1 : load_drug_library,get_drug_record~Occurrence :
    (((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      implies (forall j~Nat are I[[Drug_Library_Thread::dl::records::code,now]]#(j) =
      I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j)))
      and ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))
      implies I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true) and (0 <= I[[Drug_Library_Thread::dc,now]])
      and (0 <= I[[Drug_Library_Thread::k,now]]) and (load_drug_library@now
      implies (I[[load_drug_library::itm::value,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]))
      and (get_drug_record@now implies (I[[get_drug_record::itm::value,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]))
      and (I[[iPCA_Properties::Drug_Library_Size,now]] = 500))
    implies
    ((((((I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]
      and (I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and (not (exists j~Nat that j < valNat(I[[Drug_Library_Thread::k,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]])))
      and valNat(I[[Drug_Library_Thread::k,now]]) <= valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and (not ((not (I[[Drug_Library_Thread::dc,now]] =
      I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]]) + 1)))
      and (500 - I[[Drug_Library_Thread::k,now]] > 0)))) and (not
      (I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]]) + 1) =
      I[[Drug_Library_Thread::dc,now]]))) and (500 - I[[Drug_Library_Thread::k,now]] <= 0))
    implies
    ((I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]
      and (I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and (not (exists j~Nat that j < valNat(I[[Drug_Library_Thread::k,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]])))
      and valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) = valNat(I[[Drug_Library_Thread::k,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the search ended without the code at 500 - k <= 0:  with k <= the size, 500, k is it
  obtain ⟨-, -, -, hk0, -, -, hSize⟩ := hA
  obtain ⟨⟨⟨⟨⟨hdc, hdl, hN⟩, hle⟩, -⟩, -⟩, hneg⟩ := hP
  have hSize' : _ = _ := hSize
  obtain ⟨m, n, hm, hn, hmn⟩ := hk0
  have hm' : ((0 : ℕ) : ℤ) = m := isInt_ofInt.mp hm
  unfold IsInt at hn
  have hvS : valNat (500 : Set Item) = 500 := by
    show valNat (ofInt 500) = 500
    rw [valNat_ofInt]; rfl
  have hge : 500 ≤ n := by
    have h : IntLe (ofInt 500 - ofInt n) (ofInt 0) := by rw [← hn]; exact hneg
    rw [ofInt_sub, intLe_ofInt] at h
    omega
  have hle' : valNat (ofInt n) ≤ valNat (500 : Set Item) := by
    have h : valNat _ ≤ valNat _ := hle
    rw [hn, hSize'] at h
    exact h
  rw [valNat_ofInt, hvS] at hle'
  refine ⟨⟨hdc, hdl, hN⟩, ?_⟩
  show valNat _ = valNat _
  rw [hSize', hn, hvS, valNat_ofInt]
  omega

/-! ### Drug_Library_Thread.i::dlt3.5.2.2

Drug_Library_Thread.i: <<P and B>> S <<Q>> for if in dlt3.5.2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Drug_Library_Thread.i::dlt3.5.2
By: reduce if
P [266] << INVW() and valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) =
               valNat(I[[Drug_Library_Thread::k,now]]) >>
S [265] send new AadlEvent() via no_drug_found
Q [269] << DLL() >>
```

Reduced in `DL_2` (its obligations derived from `Drug_Library_Thread.i::dlt3.5.2.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `DL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Drug_Library_Thread.i: <<P and not B>> -> <<Q>> for if (IfThen) in dlt3.5.2

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt3.5.2
By: reduce if
P [243] << (((INVW() and valNat(I[[Drug_Library_Thread::k,now]]) <=
               valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
               and (not ((not (I[[Drug_Library_Thread::dc,now]] =
            I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]])
               + 1))) and (500 - I[[Drug_Library_Thread::k,now]] > 0))))
               and
               (not
           (I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]])
               + 1) = I[[Drug_Library_Thread::dc,now]])))
           and (not (500 - I[[Drug_Library_Thread::k,now]] <= 0)) >>
S [263] ->
Q [189] << DLL() >>
``` -/
theorem «dlt3.5.2.3» : holds (cond% << dlt3_5_2_3 : load_drug_library,get_drug_record~Occurrence :
    (((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      implies (forall j~Nat are I[[Drug_Library_Thread::dl::records::code,now]]#(j) =
      I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j)))
      and ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]))
      implies I[[iPCA_Assertions::DRUG_NOT_IN_LIBRARY,now]] = true) and (0 <= I[[Drug_Library_Thread::dc,now]])
      and (0 <= I[[Drug_Library_Thread::k,now]]) and (load_drug_library@now
      implies (I[[load_drug_library::itm::value,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]))
      and (get_drug_record@now implies (I[[get_drug_record::itm::value,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]))
      and (I[[iPCA_Properties::Drug_Library_Size,now]] = 500))
    implies
    ((((((I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]
      and (I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and (not (exists j~Nat that j < valNat(I[[Drug_Library_Thread::k,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]])))
      and valNat(I[[Drug_Library_Thread::k,now]]) <= valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and (not ((not (I[[Drug_Library_Thread::dc,now]] =
      I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]]) + 1)))
      and (500 - I[[Drug_Library_Thread::k,now]] > 0)))) and (not
      (I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]]) + 1) =
      I[[Drug_Library_Thread::dc,now]]))) and (not (500 - I[[Drug_Library_Thread::k,now]] <= 0)))
    implies
    ((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]))) >>) := by
  po_tauto

/-! ### Drug_Library_Thread.i::dlt4.1

Drug_Library_Thread.i: <<P>> S1 <<Q1>> in sequential composition for dlt4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Drug_Library_Thread.i::dlt4
By: reduce succession
P [189] << DLL()
           and (quit@now and (exists v~Item that
                                v in I[[quit::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(run) ., now are
                  not ((load_drug_library@u and (exists v~Item that
                        v in I[[load_drug_library::incomingBuffer::elements,u]]))
                            or (get_drug_record@u and (exists v~Item that
                                  v in I[[get_drug_record::incomingBuffer::elements,u]]))
                                      or (quit@u and (exists v~Item that
                                            v in I[[quit::incomingBuffer::elements,u]])))) >>
S [280] accept AadlEvent via quit
Q [281] << DLL() and quit@now >>
```

Reduced in `DL_2` (its obligations derived from `Drug_Library_Thread.i::dlt4.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `DL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end DL_1.Drug_Library_Thread.i
