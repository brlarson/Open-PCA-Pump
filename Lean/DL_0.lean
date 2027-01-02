import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# DL_0:  verification conditions of ../iPCA_Operation_Threads.sysml, ../BLESS_Types.sysml, ../Physical_Types.sysml, ../Platform/Abstract_Devices.sysml, ../Platform/Buses.sysml, ../Platform/CPAL.sysml, ../Platform/Communications.sysml, ../Platform/Device_Drivers.sysml, ../Platform/Feature_Groups.sysml, ../Platform/Functional.sysml, ../Platform/Hardware.sysml, ../Platform/Human_Machine_Interface.sysml, ../Platform/Logging.sysml, ../Platform/Operation.sysml, ../Platform/Peripherals.sysml, ../Platform/Platform.sysml, ../Platform/Platform_Properties.sysml, ../Platform/Safety.sysml, ../Platform/Security.sysml, ../Platform/Separation.sysml, ../Platform/Services.sysml, ../Platform/Storage_Services.sysml, ../iPCA_Assertions.sysml, ../iPCA_Boss.sysml, ../iPCA_Buses.sysml, ../iPCA_Communication.sysml, ../iPCA_Context.sysml, ../iPCA_Control_Panel.sysml, ../iPCA_Drug_Library.sysml, ../iPCA_Feature_Groups.sysml, ../iPCA_HMI.sysml, ../iPCA_Hardware.sysml, ../iPCA_Hazard_Sets.sysml, ../iPCA_Medical_Device.sysml, ../iPCA_Operation.sysml, ../iPCA_Peripherals.sysml, ../iPCA_Power.sysml, ../iPCA_Properties.sysml, ../iPCA_Safety.sysml, ../iPCA_Security.sysml, ../iPCA_Services.sysml, ../iPCA_Types.sysml

Generated from `DL_0.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace DL_0.Drug_Library_Thread.i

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

/-! ### Drug_Library_Thread.i::dlt1

Drug_Library_Thread.i: <<M(wait) and x>> A <<M(run)>> for dlt1: wait-[x]->run{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [202] first start;
        then accept AadlEvent via load_drug_library {
          @Assert{k=AssertKind::post; f="<< not (exists v~Item that "+
            "v in I[[Drug_Library_Thread::dl,now]]) and "+
            "load_drug_library@now >>";} }
        then assign dl := load_drug_library.itm.value;
        then done;
Q [189] << DLL() >>
```

Reduced in `DL_1` (its obligations derived from `Drug_Library_Thread.i::dlt1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `DL_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Drug_Library_Thread.i::dlt2

Drug_Library_Thread.i: <<M(run) and x>> A <<M(run)>> for dlt2: run-[x]->run{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [216] first start;
        then accept AadlEvent via load_drug_library {
          @Assert{k=AssertKind::post; f="<< DLL() and load_drug_library@now >>";} }
        then assign dl := load_drug_library.itm.value;
        then done;
Q [189] << DLL() >>
```

Reduced in `DL_1` (its obligations derived from `Drug_Library_Thread.i::dlt2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `DL_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Drug_Library_Thread.i::dlt3

Drug_Library_Thread.i: <<M(run) and x>> A <<M(run)>> for dlt3: run-[x]->run{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [228] first start;
        then accept AadlEvent via get_drug_record {
          @Assert{k=AssertKind::post; f="<< DLL() and get_drug_record@now >>";} }
        // read drug code from in port queue
        then assign dc := get_drug_record.itm.value {
          @Assert{k=AssertKind::pre; f="<< DLL() >>";}
          @Assert{k=AssertKind::post; f="<< I[[Drug_Library_Thread::dc,now]] = "+
            "I[[iPCA_Assertions::DRUG_CODE,now]] and DLL() >>";} }
        then assign k := 0 {
          @Assert{k=AssertKind::post; f="<< I[[Drug_Library_Thread::dc,now]] = "+
            "I[[iPCA_Assertions::DRUG_CODE,now]] and DLL() and I[[Drug_Library_Thread::k,now]] "+
            "= 0 >>";} }
        // look through all records in the drug library
        then while dc != (dl.records#(k + 1)).code and
            props.Drug_Library_Size - k > 0 {
          @Assert{k=AssertKind::invariant; f="<< INVW() and "+
            "valNat(I[[Drug_Library_Thread::k,now]]) <= "+
            "valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) >>";
            doc /* k <= the library's size:  so the search ending without the code gives k
              * equal to it (no_drug_found's precondition) */}
          @Assert{k=AssertKind::bound; f="<< V : := "+
            "valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) - "+
            "valNat(I[[Drug_Library_Thread::k,now]]) >>";}
          assign k := k + 1;
        }
        // check whether drug code found
        then if (dl.records#(k + 1)).code == dc {
          // found drug with requested code:  return drug record
          assign dr := dl.records#(k + 1) {
            @Assert{k=AssertKind::post; f="<< DLL() and DRUG_RECORD_HAS_CODE() >>";} }
          then assign the_drug_record.itm.value := dr {
            @Assert{k=AssertKind::post; f="<< DLL() and "+
              "I[[the_drug_record::itm::value::code,now]] = "+
              "I[[iPCA_Assertions::DRUG_CODE,now]] >>";} }
          then send the_drug_record.itm via the_drug_record;
        } else if props.Drug_Library_Size - k <= 0 {
          // drug with code not found
          send new AadlEvent() via no_drug_found {
            @Assert{k=AssertKind::pre; f="<< INVW() and "+
              "valNat(I[[iPCA_Properties::Drug_Library_Size,now]]) = "+
              "valNat(I[[Drug_Library_Thread::k,now]]) >>";}
            @Assert{k=AssertKind::post; f="<< DLL() >>";} }
        }
        then done;
Q [189] << DLL() >>
```

Reduced in `DL_1` (its obligations derived from `Drug_Library_Thread.i::dlt3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `DL_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Drug_Library_Thread.i::dlt4

Drug_Library_Thread.i: <<M(run) and x>> A <<M(done_)>> for dlt4: run-[x]->done_{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [279] first start;
        then accept AadlEvent via quit {
          @Assert{k=AssertKind::post; f="<< DLL() and quit@now >>";} }
        then done;
Q [190] << true >>
```

Reduced in `DL_1` (its obligations derived from `Drug_Library_Thread.i::dlt4`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `DL_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end DL_0.Drug_Library_Thread.i
