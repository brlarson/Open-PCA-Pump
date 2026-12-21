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

/-! ### Failure_LED.i::led1.1

Failure_LED.i: <<P>> S1 <<Q1>> in sequential composition for led1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Failure_LED.i::led1
By: reduce succession
P [144] << (illuminate@now and (exists v~Item that
                                  v in I[[illuminate::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(run) ., now are
                  not ((illuminate@u and (exists v~Item that
                                            v in I[[illuminate::incomingBuffer::elements,u]]))
                                                or (stop@u and (exists v~Item that
                                                      v in I[[stop::incomingBuffer::elements,u]]))))
                                                          >>
S [149] assign light.itm.value := illuminate.itm.value {
          // BLESS light!(true)
        }
Q [150] << (I[[light::itm::value,now]] = true implies HW_FAILED())
               and (HW_FAILED() implies I[[light::itm::value,now]] = true) >>
```

Reduced in `FL_2` (its obligations derived from `Failure_LED.i::led1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Failure_LED.i::led1.2

Failure_LED.i: <<Q1>> S2 <<Q>> in sequential composition for led1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Failure_LED.i::led1
By: reduce succession
P [150] << (I[[light::itm::value,now]] = true implies HW_FAILED())
               and (HW_FAILED() implies I[[light::itm::value,now]] = true) >>
S [152] send light.itm via light
Q [135] << true >>
```

Reduced in `FL_2` (its obligations derived from `Failure_LED.i::led1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Failure_LED.i::led2.1

Failure_LED.i: <<P>> S1 <<Q1>> in sequential composition for led2

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Failure_LED.i::led2
By: reduce succession
P [157] << (stop@now and (exists v~Item that
                            v in I[[stop::incomingBuffer::elements,now]]))
           and (forall u~Instant in birth(run) ., now are
                  not ((illuminate@u and (exists v~Item that
                                            v in I[[illuminate::incomingBuffer::elements,u]]))
                                                or (stop@u and (exists v~Item that
                                                      v in I[[stop::incomingBuffer::elements,u]]))))
                                                          >>
S [162] accept AadlEvent via stop
Q [163] << stop@now >>
```

Reduced in `FL_2` (its obligations derived from `Failure_LED.i::led2.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `FL_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end FL_1.Failure_LED.i
