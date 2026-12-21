import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# EL_0:  verification conditions of ../iPCA_Operation_Threads.sysml, ../BLESS_Types.sysml, ../Physical_Types.sysml, ../Platform/Abstract_Devices.sysml, ../Platform/Buses.sysml, ../Platform/CPAL.sysml, ../Platform/Communications.sysml, ../Platform/Device_Drivers.sysml, ../Platform/Feature_Groups.sysml, ../Platform/Functional.sysml, ../Platform/Hardware.sysml, ../Platform/Human_Machine_Interface.sysml, ../Platform/Logging.sysml, ../Platform/Operation.sysml, ../Platform/Peripherals.sysml, ../Platform/Platform.sysml, ../Platform/Platform_Properties.sysml, ../Platform/Safety.sysml, ../Platform/Security.sysml, ../Platform/Separation.sysml, ../Platform/Services.sysml, ../Platform/Storage_Services.sysml, ../iPCA_Assertions.sysml, ../iPCA_Boss.sysml, ../iPCA_Buses.sysml, ../iPCA_Communication.sysml, ../iPCA_Context.sysml, ../iPCA_Control_Panel.sysml, ../iPCA_Drug_Library.sysml, ../iPCA_Feature_Groups.sysml, ../iPCA_HMI.sysml, ../iPCA_Hardware.sysml, ../iPCA_Hazard_Sets.sysml, ../iPCA_Medical_Device.sysml, ../iPCA_Operation.sysml, ../iPCA_Peripherals.sysml, ../iPCA_Power.sysml, ../iPCA_Properties.sysml, ../iPCA_Safety.sysml, ../iPCA_Security.sysml, ../iPCA_Services.sysml, ../iPCA_Types.sysml

Generated from `EL_0.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace EL_0.Event_Logger_Thread.i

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

/-! ### Event_Logger_Thread.i::elt1

Event_Logger_Thread.i: <<M(run) and x>> A <<M(run)>> for elt1: run-[x]->run{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1127] first start;
         then accept AadlEvent via log_event {
           @Assert{k=AssertKind::post; f="<< "+
             "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and log_event@now and "+
             "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) >>";} }
         then assign an_event := log_event.itm.value {
           @Assert{k=AssertKind::pre; f="<< "+
             "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
             "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) >>";}
           @Assert{k=AssertKind::post; f="<< "+
             "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
             "I[[Event_Logger_Thread::an_event,now]] = "+
             "I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] and "+
             "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) >>";} }
         then assign event_count := event_count + 1 {
           @Assert{k=AssertKind::post; f="<< "+
             "ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) - 1) and "+
             "I[[Event_Logger_Thread::an_event,now]] = "+
             "I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] and "+
             "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) - 1 and "+
             "1 <= valNat(I[[Event_Logger_Thread::event_count,now]]) >>";} }
         then assign log := (log, an_event) {
           @Assert{k=AssertKind::post; f="<< "+
             "I[[Event_Logger_Thread::log,now]]#(valNat(I[[Event_Logger_Thread::event_count,now]])) "+
             "= I[[iPCA_Assertions::NEW_EVENT_RECORD,now]] and AXIOM_NER() and "+
             "ELT(valNat(I[[Event_Logger_Thread::event_count,now]]) - 1) and "+
             "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) >>";} }
         then done;
Q [1112] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) >>
```

Reduced in `EL_1` (its obligations derived from `Event_Logger_Thread.i::elt1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `EL_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Event_Logger_Thread.i::elt2

Event_Logger_Thread.i: <<M(run) and x>> A <<M(run)>> for elt2: run-[x]->run{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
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
S [1162] first start;
         then accept AadlEvent via get_event_log {
           @Assert{k=AssertKind::post; f="<< "+
             "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and get_event_log@now and "+
             "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) >>";} }
         then assign the_event_log.itm.value := new iPCA_Types::EventLog(log) {
           @Assert{k=AssertKind::pre; f="<< AXIOM_LOG() and "+
             "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
             "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) >>";}
           @Assert{k=AssertKind::post; f="<< AXIOM_LOG() and "+
             "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
             "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) and "+
             "I[[the_event_log::itm::value::records,now]] = "+
             "I[[iPCA_Assertions::EVENT_LOG::records,now]] >>";} }
         then send the_event_log.itm via the_event_log {
           @Assert{k=AssertKind::post; f="<< AXIOM_LOG() and "+
             "ELT(valNat(I[[Event_Logger_Thread::event_count,now]])) and "+
             "size(I[[Event_Logger_Thread::log,now]]) = valNat(I[[Event_Logger_Thread::event_count,now]]) >>";} }
         then done;
Q [1112] << ELT(valNat(I[[Event_Logger_Thread::event_count,now]]))
                and size(I[[Event_Logger_Thread::log,now]]) =
                valNat(I[[Event_Logger_Thread::event_count,now]]) >>
```

Reduced in `EL_1` (its obligations derived from `Event_Logger_Thread.i::elt2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `EL_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end EL_0.Event_Logger_Thread.i
