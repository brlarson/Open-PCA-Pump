import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# PWC_1:  PWC_0.po with successions reduced

Generated from `PWC_1.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace PWC_1.Power_Control.i

/-! ### Power_Control.i::bbc1.1.1.1

Power_Control.i: <<P and B>> S <<Q>> for if in bbc1.1.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Power_Control.i::bbc1.1.1
By: reduce if
P [221] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and (realOf(I[[Battery_Voltage::itm::value,now]]) < 0.5) >>
S [235] send new AadlEvent() via Defective_Battery
Q [233] << true >>
```

Reduced in `PWC_2` (its obligations derived from `Power_Control.i::bbc1.1.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PWC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Power_Control.i::bbc1.2.1.1

Power_Control.i: <<P and B>> S <<Q>> for if in bbc1.2.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Power_Control.i::bbc1.2.1
By: reduce if
P [221] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and (realOf(I[[Battery_Voltage::itm::value,now]]) < 1.5) >>
S [242] send new AadlEvent() via low_battery_warning
Q [240] << true >>
```

Reduced in `PWC_2` (its obligations derived from `Power_Control.i::bbc1.2.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PWC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Power_Control.i::bbc1.3.1.1

Power_Control.i: <<P and B>> S <<Q>> for if in bbc1.3.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Power_Control.i::bbc1.3.1
By: reduce if
P [221] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and ((realOf(I[[Power_Voltage::itm::value,now]]) < 4.0)
               or (realOf(I[[Power_Voltage::itm::value,now]]) > 6.0)) >>
S [250] send new AadlEvent() via voltage_oor
Q [247] << true >>
```

Reduced in `PWC_2` (its obligations derived from `Power_Control.i::bbc1.3.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PWC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Power_Control.i::bbc1.4.1.1

Power_Control.i: <<P and B>> S <<Q>> for if in bbc1.4.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Power_Control.i::bbc1.4.1
By: reduce if
P [221] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and (realOf(I[[Battery_Current::itm::value,now]]) > 0.0) >>
S [257] assign Using_Battery_Power.itm.value := true
Q [262] << (I[[Using_Battery_Power::itm::value,now]] = true
               implies realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0)
               and (realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0
               implies I[[Using_Battery_Power::itm::value,now]] = true) >>
```

Reduced in `PWC_2` (its obligations derived from `Power_Control.i::bbc1.4.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PWC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Power_Control.i::bbc1.4.1.2

Power_Control.i: <<P and not B>> S <<Q>> for if in bbc1.4.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Power_Control.i::bbc1.4.1
By: reduce if
P [221] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and (not (realOf(I[[Battery_Current::itm::value,now]]) > 0.0)) >>
S [259] assign Using_Battery_Power.itm.value := false
Q [262] << (I[[Using_Battery_Power::itm::value,now]] = true
               implies realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0)
               and (realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0
               implies I[[Using_Battery_Power::itm::value,now]] = true) >>
```

Reduced in `PWC_2` (its obligations derived from `Power_Control.i::bbc1.4.1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PWC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Power_Control.i::bbc1.4.2

Power_Control.i: <<P2>> S2 <<Q>> in sequential composition for bbc1.4

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Power_Control.i::bbc1.4
By: reduce succession
P [262] << (I[[Using_Battery_Power::itm::value,now]] = true
               implies realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0)
               and (realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0
               implies I[[Using_Battery_Power::itm::value,now]] = true) >>
S [261] send Using_Battery_Power.itm via Using_Battery_Power
Q [255] << true >>
```

Reduced in `PWC_2` (its obligations derived from `Power_Control.i::bbc1.4.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PWC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Power_Control.i: <<P>> -> <<Premaining>> for fork (ForkJoin) in bbc1

`P implies Q` at every instant `now`.

```
From: Power_Control.i::bbc1
By: reduce fork
P [221] << ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
           and (forall u~Instant in birth(run) ., now are
                  not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)) >>
S [268] ->
Q [269] << AXIOM_RBT() >>
``` -/
theorem «bbc1.5» : holds (cond% << bbc1_5 : run~Occurrence :
    (((I[[Power_Control::remaining_btty_time,now]] = I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]))
      and (realOf(I[[Battery_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]))
      and (realOf(I[[Battery_Current::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]))
      and (realOf(I[[Power_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]))
      and (realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]) = 0.5)
      and (realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]]) = 1.5)
      and (realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) = 4.0)
      and (realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]) = 6.0))
    implies
    ((ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
      and (forall u~Instant in birth(run) ., now are not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
    implies
    ((I[[Power_Control::remaining_btty_time,now]] = I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- BLESS's axiom, assumed
  exact hA.1

/-! ### Power_Control.i::bbc1.6.1

Power_Control.i: <<P>> S1 <<Q1>> in sequential composition for bbc1.6

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Power_Control.i::bbc1.6
By: reduce succession
P [269] << AXIOM_RBT() >>
S [271] assign Remaining_Battery_Time.itm.value := remaining_btty_time
Q [272] << realOf(I[[Remaining_Battery_Time::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]) >>
```

Reduced in `PWC_2` (its obligations derived from `Power_Control.i::bbc1.6.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PWC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Power_Control.i::bbc1.6.2

Power_Control.i: <<Q1>> S2 <<Q>> in sequential composition for bbc1.6

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Power_Control.i::bbc1.6
By: reduce succession
P [272] << realOf(I[[Remaining_Battery_Time::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]) >>
S [274] send Remaining_Battery_Time.itm via Remaining_Battery_Time
Q [268] << true >>
```

Reduced in `PWC_2` (its obligations derived from `Power_Control.i::bbc1.6.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PWC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end PWC_1.Power_Control.i
