import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# FL_1:  FL_0.po with successions reduced

Generated from `FL_1.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace FL_1.Failure_LED.i

/-! ### Failure_LED.i::led0.1

Failure_LED.i: <<P>> S1 <<Q1>> in sequential composition for led0

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Failure_LED.i::led0
By: reduce succession
P [130] << seconds(now) = 0 >>
S [143] assign light.itm.value := false
Q [144] << I[[light::itm::value,now]] = false >>
```

Reduced in `FL_2` (its obligations derived from `Failure_LED.i::led0.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Failure_LED.i::led0.2

Failure_LED.i: <<Q1>> S2 <<Q>> in sequential composition for led0

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Failure_LED.i::led0
By: reduce succession
P [144] << I[[light::itm::value,now]] = false >>
S [145] send light.itm via light
Q [132] << I[[light::itm::value,now]] = false >>
```

Reduced in `FL_2` (its obligations derived from `Failure_LED.i::led0.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Failure_LED.i::led1.1

Failure_LED.i: <<P>> S1 <<Q1>> in sequential composition for led1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Failure_LED.i::led1
By: reduce succession
P [132] << (I[[light::itm::value,now]] = false)
           and (illuminate@now and (exists v~Item that
                                      v in I[[illuminate::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(run) ., now are
                  not ((illuminate@u and (exists v~Item that
                                            v in I[[illuminate::incomingBuffer::elements,u]]))
                                                or (stop@u and (exists v~Item that
                                                      v in I[[stop::incomingBuffer::elements,u]]))))
                                                          >>
S [155] accept AadlEvent via illuminate
Q [156] << HW_FAILED() >>
```

Reduced in `FL_2` (its obligations derived from `Failure_LED.i::led1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Failure_LED.i::led1.2

Failure_LED.i: <<Q1>> S2 <<Q2>> in sequential composition for led1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Failure_LED.i::led1
By: reduce succession
P [156] << HW_FAILED() >>
S [157] assign light.itm.value := true {
          // BLESS light!(true)
        }
Q [158] << I[[light::itm::value,now]] = true and HW_FAILED() >>
```

Reduced in `FL_2` (its obligations derived from `Failure_LED.i::led1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Failure_LED.i::led1.3

Failure_LED.i: <<Q2>> S3 <<Q>> in sequential composition for led1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Failure_LED.i::led1
By: reduce succession
P [158] << I[[light::itm::value,now]] = true and HW_FAILED() >>
S [159] send light.itm via light
Q [135] << I[[light::itm::value,now]] = true and HW_FAILED() >>
```

Reduced in `FL_2` (its obligations derived from `Failure_LED.i::led1.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Failure_LED.i::led2.1

Failure_LED.i: <<P>> S1 <<Q1>> in sequential composition for led2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Failure_LED.i::led2
By: reduce succession
P [132] << (I[[light::itm::value,now]] = false)
           and (stop@now and (exists v~Item that
                                v in I[[stop::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(run) ., now are
                  not ((illuminate@u and (exists v~Item that
                                            v in I[[illuminate::incomingBuffer::elements,u]]))
                                                or (stop@u and (exists v~Item that
                                                      v in I[[stop::incomingBuffer::elements,u]]))))
                                                          >>
S [169] accept AadlEvent via stop
Q [170] << stop@now >>
```

Reduced in `FL_2` (its obligations derived from `Failure_LED.i::led2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Failure_LED.i::led3.1

Failure_LED.i: <<P>> S1 <<Q1>> in sequential composition for led3

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Failure_LED.i::led3
By: reduce succession
P [135] << (I[[light::itm::value,now]] = true and HW_FAILED())
           and (stop@now and (exists v~Item that
                                v in I[[stop::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(lit) ., now are
                  not (stop@u and (exists v~Item that
                                     v in I[[stop::incomingBuffer::elements,u]]))) >>
S [180] accept AadlEvent via stop
Q [181] << stop@now >>
```

Reduced in `FL_2` (its obligations derived from `Failure_LED.i::led3.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end FL_1.Failure_LED.i
