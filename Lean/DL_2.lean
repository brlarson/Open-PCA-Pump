import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# DL_2:  DL_1.po with atomic actions reduced

Generated from `DL_2.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace DL_2.Drug_Library_Thread.i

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

/-- Drug_Library_Thread.i: <<P>> -> <<Q>> for input on port load_drug_library (Accept) in dlt1.1

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt1.1
By: Accept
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
S [203] ->
Q [204] << not (exists v~Item that
                  v in I[[Drug_Library_Thread::dl,now]]) and load_drug_library@now >>
``` -/
theorem «dlt1.1.1» : holds (cond% << dlt1_1_1 : load_drug_library,get_drug_record,wait~Occurrence :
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
    (((not (exists v~Item that v in I[[Drug_Library_Thread::dl,now]]))
      and (load_drug_library@now and (exists v~Item that v in I[[load_drug_library::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(wait) ., now are not (load_drug_library@u
      and (exists v~Item that v in I[[load_drug_library::incomingBuffer::elements,u]]))))
    implies
    (not (exists v~Item that v in I[[Drug_Library_Thread::dl,now]]) and load_drug_library@now)) >>) := by
  po_tauto

/-- Drug_Library_Thread.i: <<P>> -> <<Q[dl := load_drug_library.itm.value]>> for assignment (Assignment, wp) in dlt1.2

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt1.2
By: Assignment
P [204] << not (exists v~Item that
                  v in I[[Drug_Library_Thread::dl,now]]) and load_drug_library@now >>
S [207] ->
Q [189] << (I[[load_drug_library::itm::value,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]) >>
``` -/
theorem «dlt1.2.1» : holds (cond% << dlt1_2_1 : load_drug_library,get_drug_record~Occurrence :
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
    ((not (exists v~Item that v in I[[Drug_Library_Thread::dl,now]]) and load_drug_library@now)
    implies
    ((I[[load_drug_library::itm::value,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]))) >>) := by
  po_tauto

/-- Drug_Library_Thread.i: <<P>> -> <<Q>> for input on port load_drug_library (Accept) in dlt2.1

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt2.1
By: Accept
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
S [217] ->
Q [218] << DLL() and load_drug_library@now >>
``` -/
theorem «dlt2.1.1» : holds (cond% << dlt2_1_1 : load_drug_library,get_drug_record,quit,run~Occurrence :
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
    (((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and (load_drug_library@now and (exists v~Item that v in I[[load_drug_library::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(run) ., now are not ((load_drug_library@u
      and (exists v~Item that v in I[[load_drug_library::incomingBuffer::elements,u]]))
      or (get_drug_record@u and (exists v~Item that v in I[[get_drug_record::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    ((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]) and load_drug_library@now)) >>) := by
  po_tauto

/-- Drug_Library_Thread.i: <<P>> -> <<Q[dl := load_drug_library.itm.value]>> for assignment (Assignment, wp) in dlt2.2

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt2.2
By: Assignment
P [218] << DLL() and load_drug_library@now >>
S [219] ->
Q [189] << (I[[load_drug_library::itm::value,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]) >>
``` -/
theorem «dlt2.2.1» : holds (cond% << dlt2_2_1 : load_drug_library,get_drug_record~Occurrence :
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
    (((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]) and load_drug_library@now)
    implies
    ((I[[load_drug_library::itm::value,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]))) >>) := by
  po_tauto

/-- Drug_Library_Thread.i: <<P>> -> <<Q>> for input on port get_drug_record (Accept) in dlt3.1

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt3.1
By: Accept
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
S [229] ->
Q [230] << (DLL() and get_drug_record@now)
           and DLL() >>
``` -/
theorem «dlt3.1.1» : holds (cond% << dlt3_1_1 : load_drug_library,get_drug_record,quit,run~Occurrence :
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
    (((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and (get_drug_record@now and (exists v~Item that v in I[[get_drug_record::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(run) ., now are not ((load_drug_library@u
      and (exists v~Item that v in I[[load_drug_library::incomingBuffer::elements,u]]))
      or (get_drug_record@u and (exists v~Item that v in I[[get_drug_record::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    (((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]) and get_drug_record@now)
      and (I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]))) >>) := by
  po_tauto

/-- Drug_Library_Thread.i: <<P>> -> <<Q[dc := get_drug_record.itm.value]>> for assignment (Assignment, wp) in dlt3.2

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt3.2
By: Assignment
P [230] << (DLL() and get_drug_record@now)
           and DLL() >>
S [232] ->
Q [234] << I[[get_drug_record::itm::value,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] and DLL() >>
``` -/
theorem «dlt3.2.1» : holds (cond% << dlt3_2_1 : load_drug_library,get_drug_record~Occurrence :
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
    ((((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]) and get_drug_record@now)
      and (I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]))
    implies
    (I[[get_drug_record::itm::value,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]
      and (I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]))) >>) := by
  po_tauto

/-- Drug_Library_Thread.i: <<P>> -> <<Q[k := 0]>> for assignment (Assignment, wp) in dlt3.3

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt3.3
By: Assignment
P [234] << I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] and DLL() >>
S [236] ->
Q [237] << I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] and DLL()
               and 0 = 0 >>
``` -/
theorem «dlt3.3.1» : holds (cond% << dlt3_3_1 : load_drug_library,get_drug_record~Occurrence :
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
      and (I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]))
    implies
    (I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]
      and (I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]) and 0 = 0)) >>) := by
  po_tauto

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

/-- Drug_Library_Thread.i: <<P>> -> <<Q[k := k + 1]>> for assignment (Assignment, wp) in dlt3.4.2

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt3.4.2
By: Assignment
P [243] << (INVW() and valNat(I[[Drug_Library_Thread::k,now]]) <=
               valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
           and ((not (I[[Drug_Library_Thread::dc,now]] =
            I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]])
               + 1))) and (500 - I[[Drug_Library_Thread::k,now]] > 0)) >>
S [251] ->
Q [243] << (I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] and DLL()
               and (not (exists j~Nat that
                           j < valNat((I[[Drug_Library_Thread::k,now]] + 1))
                               and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) =
                               I[[iPCA_Assertions::DRUG_CODE,now]])))
                               and valNat((I[[Drug_Library_Thread::k,now]] + 1)) <=
                               valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) >>
``` -/
theorem «dlt3.4.2.1» : holds (cond% << dlt3_4_2_1 : load_drug_library,get_drug_record~Occurrence :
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
    ((((I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]
      and (I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and (not (exists j~Nat that j < valNat(I[[Drug_Library_Thread::k,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]])))
      and valNat(I[[Drug_Library_Thread::k,now]]) <= valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and ((not (I[[Drug_Library_Thread::dc,now]] =
      I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]]) + 1)))
      and (500 - I[[Drug_Library_Thread::k,now]] > 0)))
    implies
    ((I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]
      and (I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and (not (exists j~Nat that j < valNat((I[[Drug_Library_Thread::k,now]] + 1))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]])))
      and valNat((I[[Drug_Library_Thread::k,now]] + 1)) <= valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- k is an integer n, 0 <= n < 500 (the loop's condition):  k + 1 <= the size, 500;  and no
  -- match before k + 1 -- none before k (NDF(k)), and none at k + 1, where dl's code, which is
  -- DRUG_LIBRARY's (the library loaded), is not dc, DRUG_CODE
  obtain ⟨hRec, -, -, hk0, -, -, hSize⟩ := hA
  obtain ⟨⟨⟨hdc, hdl, hN⟩, -⟩, hne, hpos⟩ := hP
  have hdc' : _ = _ := hdc
  have hSize' : _ = _ := hSize
  obtain ⟨m, n, hm, hn, hmn⟩ := hk0
  have hm' : ((0 : ℕ) : ℤ) = m := isInt_ofInt.mp hm
  unfold IsInt at hn
  have hvk : valNat (ofInt n) = n.toNat := valNat_ofInt n
  have hv1 : valNat (ofInt n + 1) = (n + 1).toNat := by
    show valNat (ofInt n + ofInt 1) = _
    rw [ofInt_add, valNat_ofInt]
  have hvS : valNat (500 : Set Item) = 500 := by
    show valNat (ofInt 500) = 500
    rw [valNat_ofInt]; rfl
  have hlt : n < 500 := by
    have h : IntLt (ofInt 0) (ofInt 500 - ofInt n) := by rw [← hn]; exact hpos
    rw [ofInt_sub, intLt_ofInt] at h
    omega
  rw [hn] at hne hN ⊢
  rw [hSize']
  refine ⟨⟨hdc, hdl, ?_⟩, ?_⟩
  · rintro ⟨j, hj, hc⟩
    have hj' : j < (n + 1).toNat := by rw [← hv1]; exact hj
    rcases Nat.lt_or_ge j n.toNat with h | h
    · exact hN ⟨j, by rw [hvk]; exact h, hc⟩
    · have hjn : j = n.toNat := by omega
      subst hjn
      have hrec := (hRec hdl) (n.toNat + 1)
      have hrec' : _ = _ := hrec
      have hc' : _ = _ := hc
      apply hne
      rw [hvk]
      exact (hdc'.trans hc'.symm).trans hrec'.symm
  · show valNat _ ≤ valNat _
    rw [hv1, hvS]
    omega

/-- Drug_Library_Thread.i: <<P>> -> <<Q[k := k + 1]>> for assignment (Assignment, wp) in dlt3.4.3

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt3.4.3
By: Assignment
P [243] << ((INVW() and valNat(I[[Drug_Library_Thread::k,now]]) <=
               valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
               and ((not (I[[Drug_Library_Thread::dc,now]] =
            I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]])
               + 1))) and (500 - I[[Drug_Library_Thread::k,now]] > 0)))
           and ((valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) -
               valNat(I[[Drug_Library_Thread::k,now]])) = V0) >>
S [251] ->
Q [248] << (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) -
               valNat((I[[Drug_Library_Thread::k,now]] + 1))) < V0 >>
``` -/
theorem «dlt3.4.3.1» : holds (cond% << dlt3_4_3_1 : load_drug_library,get_drug_record~Occurrence :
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
    (((((I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]
      and (I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and (not (exists j~Nat that j < valNat(I[[Drug_Library_Thread::k,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]])))
      and valNat(I[[Drug_Library_Thread::k,now]]) <= valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and ((not (I[[Drug_Library_Thread::dc,now]] =
      I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]]) + 1)))
      and (500 - I[[Drug_Library_Thread::k,now]] > 0))) and ((valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) -
      valNat(I[[Drug_Library_Thread::k,now]])) = V0))
    implies
    ((valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) - valNat((I[[Drug_Library_Thread::k,now]] + 1))) < V0)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the bound, size - k, decreases:  k < 500, the size (the loop's condition), so
  -- size - (k + 1) < size - k, in natural numbers too
  obtain ⟨-, -, -, hk0, -, -, hSize⟩ := hA
  obtain ⟨⟨-, -, hpos⟩, hV⟩ := hP
  have hSize' : _ = _ := hSize
  have hV' : _ = _ := hV
  obtain ⟨m, n, hm, hn, hmn⟩ := hk0
  have hm' : ((0 : ℕ) : ℤ) = m := isInt_ofInt.mp hm
  unfold IsInt at hn
  have hlt : n < 500 := by
    have h : IntLt (ofInt 0) (ofInt 500 - ofInt n) := by rw [← hn]; exact hpos
    rw [ofInt_sub, intLt_ofInt] at h
    omega
  have hvS : valNat (500 : Set Item) = 500 := by
    show valNat (ofInt 500) = 500
    rw [valNat_ofInt]; rfl
  have hv1 : valNat (ofInt n + 1) = (n + 1).toNat := by
    show valNat (ofInt n + ofInt 1) = _
    rw [ofInt_add, valNat_ofInt]
  show _ < _
  rw [← hV', hSize', hn, hvS, hv1, valNat_ofInt]
  omega

/-- Drug_Library_Thread.i: <<P>> -> <<Q[dr := dl.records#(k + 1)]>> for assignment (Assignment, wp) in dlt3.5.1.1

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt3.5.1.1
By: Assignment
P [243] << ((INVW() and valNat(I[[Drug_Library_Thread::k,now]]) <=
               valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
               and (not ((not (I[[Drug_Library_Thread::dc,now]] =
            I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]])
               + 1))) and (500 - I[[Drug_Library_Thread::k,now]] > 0))))
           and
           (I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]])
               + 1) = I[[Drug_Library_Thread::dc,now]]) >>
S [256] ->
Q [257] << DLL()
               and
           (I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]])
               + 1) = I[[iPCA_Assertions::DRUG_CODE,now]]) >>
``` -/
theorem «dlt3.5.1.1.1» : holds (cond% << dlt3_5_1_1_1 : load_drug_library,get_drug_record~Occurrence :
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
    (((((I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]
      and (I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and (not (exists j~Nat that j < valNat(I[[Drug_Library_Thread::k,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]])))
      and valNat(I[[Drug_Library_Thread::k,now]]) <= valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and (not ((not (I[[Drug_Library_Thread::dc,now]] =
      I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]]) + 1)))
      and (500 - I[[Drug_Library_Thread::k,now]] > 0)))) and
      (I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]]) + 1) =
      I[[Drug_Library_Thread::dc,now]]))
    implies
    ((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and (I[[Drug_Library_Thread::dl::records::code,now]]#(valNat(I[[Drug_Library_Thread::k,now]]) + 1) =
      I[[iPCA_Assertions::DRUG_CODE,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the record found has dc's code, DRUG_CODE (INVW)
  obtain ⟨⟨⟨⟨hdc, hdl, -⟩, -⟩, -⟩, hf⟩ := hP
  have hdc' : _ = _ := hdc
  have hf' : _ = _ := hf
  exact ⟨hdl, hf'.trans hdc'⟩

/-- Drug_Library_Thread.i: <<P>> -> <<Q[the_drug_record.itm.value := dr]>> for assignment (Assignment, wp) in dlt3.5.1.2

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt3.5.1.2
By: Assignment
P [257] << DLL() and DRUG_RECORD_HAS_CODE() >>
S [258] ->
Q [259] << DLL() and I[[Drug_Library_Thread::dr::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >>
``` -/
theorem «dlt3.5.1.2.1» : holds (cond% << dlt3_5_1_2_1 : load_drug_library,get_drug_record~Occurrence :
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
    (((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and (I[[Drug_Library_Thread::dr::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]))
    implies
    ((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and I[[Drug_Library_Thread::dr::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])) >>) := by
  po_tauto

/-- Drug_Library_Thread.i: <<P>> -> <<M(the_drug_record)>> for output on event port the_drug_record (SendEventPort) in dlt3.5.1.3

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt3.5.1.3
By: SendEventPort
P [259] << DLL() and I[[the_drug_record::itm::value::code,now]] =
               I[[iPCA_Assertions::DRUG_CODE,now]] >>
S [262] ->
Q [89] << I[[the_drug_record::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]] >>
``` -/
theorem «dlt3.5.1.3.1» : holds (cond% << dlt3_5_1_3_1 : load_drug_library,get_drug_record~Occurrence :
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
    (((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and I[[the_drug_record::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])
    implies
    (I[[the_drug_record::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]])) >>) := by
  po_tauto

/-- Drug_Library_Thread.i: <<P and the_drug_record@now and Occurs(the_drug_record,now)>> -> <<Q>> for output on event port the_drug_record (SendEventPort) in dlt3.5.1.3

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt3.5.1.3
By: SendEventPort
P [259] << (DLL() and I[[the_drug_record::itm::value::code,now]] =
               I[[iPCA_Assertions::DRUG_CODE,now]])
           and the_drug_record@now
           and Occurs(the_drug_record,now) >>
S [262] ->
Q [189] << DLL() >>
``` -/
theorem «dlt3.5.1.3.2» : holds (cond% << dlt3_5_1_3_2 : load_drug_library,get_drug_record,the_drug_record~Occurrence :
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
    ((((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and I[[the_drug_record::itm::value::code,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]) and the_drug_record@now
      and Occurs(the_drug_record,now))
    implies
    ((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]))) >>) := by
  po_tauto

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

/-- Drug_Library_Thread.i: <<P>> -> <<M(no_drug_found)>> for output on event port no_drug_found (SendEventPort) in dlt3.5.2.2

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt3.5.2.2
By: SendEventPort
P [266] << INVW() and valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) =
               valNat(I[[Drug_Library_Thread::k,now]]) >>
S [265] ->
Q [95] << NDF(DLS()) >>
``` -/
theorem «dlt3.5.2.2.1» : holds (cond% << dlt3_5_2_2_1 : load_drug_library,get_drug_record~Occurrence :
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
    (((I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]
      and (I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and (not (exists j~Nat that j < valNat(I[[Drug_Library_Thread::k,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]])))
      and valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) = valNat(I[[Drug_Library_Thread::k,now]]))
    implies
    ((not (exists j~Nat that j < (valNat(I[[iPCA_Properties::Drug_Library_Size,now]]))
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- the library's size is k:  INVW's NDF(k) is NDF(DLS())
  obtain ⟨⟨-, -, hN⟩, hs⟩ := hP
  have hs' : _ = _ := hs
  rw [hs']
  exact hN

/-- Drug_Library_Thread.i: <<P and no_drug_found@now and Occurs(no_drug_found,now)>> -> <<Q>> for output on event port no_drug_found (SendEventPort) in dlt3.5.2.2

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt3.5.2.2
By: SendEventPort
P [266] << (INVW() and valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) =
               valNat(I[[Drug_Library_Thread::k,now]]))
           and no_drug_found@now
           and Occurs(no_drug_found,now) >>
S [265] ->
Q [269] << DLL() >>
``` -/
theorem «dlt3.5.2.2.2» : holds (cond% << dlt3_5_2_2_2 : load_drug_library,get_drug_record,no_drug_found~Occurrence :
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
    ((((I[[Drug_Library_Thread::dc,now]] = I[[iPCA_Assertions::DRUG_CODE,now]]
      and (I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and (not (exists j~Nat that j < valNat(I[[Drug_Library_Thread::k,now]])
      and I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1) = I[[iPCA_Assertions::DRUG_CODE,now]])))
      and valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) = valNat(I[[Drug_Library_Thread::k,now]]))
      and no_drug_found@now and Occurs(no_drug_found,now))
    implies
    ((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]))) >>) := by
  po_tauto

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

/-- Drug_Library_Thread.i: <<P>> -> <<Q>> for input on port quit (Accept) in dlt4.1

`P implies Q` at every instant `now`.

```
From: Drug_Library_Thread.i::dlt4.1
By: Accept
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
S [280] ->
Q [281] << DLL() and quit@now >>
``` -/
theorem «dlt4.1.1» : holds (cond% << dlt4_1_1 : load_drug_library,get_drug_record,quit,run~Occurrence :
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
    (((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]])
      and (quit@now and (exists v~Item that v in I[[quit::incomingBuffer::elements,now]]))
      and (forall u~Instant in birth(run) ., now are not ((load_drug_library@u
      and (exists v~Item that v in I[[load_drug_library::incomingBuffer::elements,u]]))
      or (get_drug_record@u and (exists v~Item that v in I[[get_drug_record::incomingBuffer::elements,u]]))
      or (quit@u and (exists v~Item that v in I[[quit::incomingBuffer::elements,u]])))))
    implies
    ((I[[Drug_Library_Thread::dl,now]] = I[[iPCA_Assertions::DRUG_LIBRARY,now]]) and quit@now)) >>) := by
  po_tauto

end DL_2.Drug_Library_Thread.i
