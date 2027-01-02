import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# FL_0:  verification conditions of ../iPCA_Operation_Threads.sysml, ../BLESS_Types.sysml, ../Physical_Types.sysml, ../Platform/Abstract_Devices.sysml, ../Platform/Buses.sysml, ../Platform/CPAL.sysml, ../Platform/Communications.sysml, ../Platform/Device_Drivers.sysml, ../Platform/Feature_Groups.sysml, ../Platform/Functional.sysml, ../Platform/Hardware.sysml, ../Platform/Human_Machine_Interface.sysml, ../Platform/Logging.sysml, ../Platform/Operation.sysml, ../Platform/Peripherals.sysml, ../Platform/Platform.sysml, ../Platform/Platform_Properties.sysml, ../Platform/Safety.sysml, ../Platform/Security.sysml, ../Platform/Separation.sysml, ../Platform/Services.sysml, ../Platform/Storage_Services.sysml, ../iPCA_Assertions.sysml, ../iPCA_Boss.sysml, ../iPCA_Buses.sysml, ../iPCA_Communication.sysml, ../iPCA_Context.sysml, ../iPCA_Control_Panel.sysml, ../iPCA_Drug_Library.sysml, ../iPCA_Feature_Groups.sysml, ../iPCA_HMI.sysml, ../iPCA_Hardware.sysml, ../iPCA_Hazard_Sets.sysml, ../iPCA_Medical_Device.sysml, ../iPCA_Operation.sysml, ../iPCA_Peripherals.sysml, ../iPCA_Power.sysml, ../iPCA_Properties.sysml, ../iPCA_Safety.sysml, ../iPCA_Security.sysml, ../iPCA_Services.sysml, ../iPCA_Types.sysml

Generated from `FL_0.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace FL_0.Failure_LED.i

/-! ### Failure_LED.i::led0

Failure_LED.i: <<M(powerOn) and x>> A <<M(run)>> for led0: powerOn-[x]->run{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [130] << seconds(now) = 0 >>
S [142] first start;
        then assign light.itm.value := false {
          @Assert{k=AssertKind::post; f="<< I[[light::itm::value,now]] = false >>";} }
        then send light.itm via light;
        then done;
Q [132] << I[[light::itm::value,now]] = false >>
```

Reduced in `FL_1` (its obligations derived from `Failure_LED.i::led0`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FL_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Failure_LED.i::led1

Failure_LED.i: <<M(run) and x>> A <<M(lit)>> for led1: run-[x]->lit{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [132] << (I[[light::itm::value,now]] = false)
           and (illuminate@now and (exists v~Item that
                                      v in I[[illuminate::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(run) ., now are
                  not ((illuminate@u and (exists v~Item that
                                            v in I[[illuminate::incomingBuffer::elements,u]]))
                                                or (stop@u and (exists v~Item that
                                                      v in I[[stop::incomingBuffer::elements,u]]))))
                                                          >>
S [154] first start;
        then accept AadlEvent via illuminate {
          @Assert{k=AssertKind::post; f="<< HW_FAILED() >>";} }
        then assign light.itm.value := true {  // BLESS light!(true)
          @Assert{k=AssertKind::post; f="<< I[[light::itm::value,now]] = true and HW_FAILED() >>";} }
        then send light.itm via light;
        then done;
Q [135] << I[[light::itm::value,now]] = true and HW_FAILED() >>
```

Reduced in `FL_1` (its obligations derived from `Failure_LED.i::led1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FL_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Failure_LED.i::led2

Failure_LED.i: <<M(run) and x>> A <<M(done_)>> for led2: run-[x]->done_{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [132] << (I[[light::itm::value,now]] = false)
           and (stop@now and (exists v~Item that
                                v in I[[stop::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(run) ., now are
                  not ((illuminate@u and (exists v~Item that
                                            v in I[[illuminate::incomingBuffer::elements,u]]))
                                                or (stop@u and (exists v~Item that
                                                      v in I[[stop::incomingBuffer::elements,u]]))))
                                                          >>
S [168] first start;
        then accept AadlEvent via stop {
          @Assert{k=AssertKind::post; f="<< stop@now >>";} }
        then done;
Q [137] << true >>
```

Reduced in `FL_1` (its obligations derived from `Failure_LED.i::led2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FL_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Failure_LED.i::led3

Failure_LED.i: <<M(lit) and x>> A <<M(done_)>> for led3: lit-[x]->done_{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [135] << (I[[light::itm::value,now]] = true and HW_FAILED())
           and (stop@now and (exists v~Item that
                                v in I[[stop::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(lit) ., now are
                  not (stop@u and (exists v~Item that
                                     v in I[[stop::incomingBuffer::elements,u]]))) >>
S [179] first start;
        then accept AadlEvent via stop {
          @Assert{k=AssertKind::post; f="<< stop@now >>";} }
        then done;
Q [137] << true >>
```

Reduced in `FL_1` (its obligations derived from `Failure_LED.i::led3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FL_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end FL_0.Failure_LED.i
