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
P [244] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and (realOf(I[[Battery_Voltage::itm::value,now]]) < 0.5) >>
S [261] send new AadlEvent() via Defective_Battery
Q [259] << true >>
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
P [244] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and ((realOf(I[[Battery_Voltage::itm::value,now]]) < 1.5)
               and (realOf(I[[Battery_Voltage::itm::value,now]]) >= 0.5)) >>
S [269] send new AadlEvent() via low_battery_warning
Q [266] << true >>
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
P [244] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and ((realOf(I[[Power_Voltage::itm::value,now]]) < 4.0)
               or (realOf(I[[Power_Voltage::itm::value,now]]) > 6.0)) >>
S [277] send new AadlEvent() via voltage_oor
Q [274] << true >>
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
P [244] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and (realOf(I[[Power_Voltage::itm::value,now]]) < 1.0) >>
S [284] send new AadlEvent() via supply_failure
Q [282] << true >>
```

Reduced in `PWC_2` (its obligations derived from `Power_Control.i::bbc1.4.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PWC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Power_Control.i::bbc1.5.1.1

Power_Control.i: <<P and B>> S <<Q>> for if in bbc1.5.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Power_Control.i::bbc1.5.1
By: reduce if
P [244] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and ((realOf(I[[Battery_Voltage::itm::value,now]]) < 0.5)
               and ((realOf(I[[Power_Voltage::itm::value,now]]) < 4.0)
               or (realOf(I[[Power_Voltage::itm::value,now]]) > 6.0))) >>
S [293] send new AadlEvent() via no_power
Q [289] << true >>
```

Reduced in `PWC_2` (its obligations derived from `Power_Control.i::bbc1.5.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PWC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Power_Control.i::bbc1.6.1.1

Power_Control.i: <<P and B>> S <<Q>> for if in bbc1.6.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Power_Control.i::bbc1.6.1
By: reduce if
P [244] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and (realOf(I[[Battery_Current::itm::value,now]]) > 0.0) >>
S [300] send new AadlEvent() via battery_backup
Q [298] << true >>
```

Reduced in `PWC_2` (its obligations derived from `Power_Control.i::bbc1.6.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PWC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Power_Control.i::bbc1.7.1.1

Power_Control.i: <<P and B>> S <<Q>> for if in bbc1.7.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Power_Control.i::bbc1.7.1
By: reduce if
P [244] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and (realOf(I[[Battery_Current::itm::value,now]]) > 0.0) >>
S [307] assign Using_Battery_Power.itm.value := true
Q [312] << (I[[Using_Battery_Power::itm::value,now]] = true
               implies realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0)
               and (realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0
               implies I[[Using_Battery_Power::itm::value,now]] = true) >>
```

Reduced in `PWC_2` (its obligations derived from `Power_Control.i::bbc1.7.1.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PWC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Power_Control.i::bbc1.7.1.2

Power_Control.i: <<P and not B>> S <<Q>> for if in bbc1.7.1

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Power_Control.i::bbc1.7.1
By: reduce if
P [244] << (ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
               and (forall u~Instant in birth(run) ., now are
                      not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
           and (not (realOf(I[[Battery_Current::itm::value,now]]) > 0.0)) >>
S [309] assign Using_Battery_Power.itm.value := false
Q [312] << (I[[Using_Battery_Power::itm::value,now]] = true
               implies realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0)
               and (realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0
               implies I[[Using_Battery_Power::itm::value,now]] = true) >>
```

Reduced in `PWC_2` (its obligations derived from `Power_Control.i::bbc1.7.1.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PWC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Power_Control.i::bbc1.7.2

Power_Control.i: <<P2>> S2 <<Q>> in sequential composition for bbc1.7

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Power_Control.i::bbc1.7
By: reduce succession
P [312] << (I[[Using_Battery_Power::itm::value,now]] = true
               implies realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0)
               and (realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]) > 0
               implies I[[Using_Battery_Power::itm::value,now]] = true) >>
S [311] send Using_Battery_Power.itm via Using_Battery_Power
Q [305] << true >>
```

Reduced in `PWC_2` (its obligations derived from `Power_Control.i::bbc1.7.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PWC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Power_Control.i: <<P>> -> <<Premaining>> for fork (ForkJoin) in bbc1

`P implies Q` at every instant `now`.

```
From: Power_Control.i::bbc1
By: reduce fork
P [244] << ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
           and (forall u~Instant in birth(run) ., now are
                  not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)) >>
S [318] ->
Q [319] << AXIOM_RBT() >>
``` -/
theorem «bbc1.8» : holds (cond% << bbc1_8 : run~Occurrence :
    (((I[[Power_Control::remaining_btty_time,now]] = I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]))
      and (realOf(I[[Battery_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_VOLTAGE,now]]))
      and (realOf(I[[Battery_Current::itm::value,now]]) = realOf(I[[iPCA_Assertions::BATTERY_CURRENT,now]]))
      and (realOf(I[[Power_Voltage::itm::value,now]]) = realOf(I[[iPCA_Assertions::POWER_VOLTAGE,now]]))
      and (realOf(I[[iPCA_Properties::Defective_Battery_Voltage,now]]) = 0.5)
      and (realOf(I[[iPCA_Properties::Low_Battery_Voltage,now]]) = 1.5)
      and (realOf(I[[iPCA_Properties::Minimum_Power_Voltage,now]]) = 4.0)
      and (realOf(I[[iPCA_Properties::Maximum_Power_Voltage,now]]) = 6.0)
      and (realOf(I[[iPCA_Properties::Power_Failure_Voltage,now]]) = 1.0))
    implies
    ((ElapsedSince(run,realOf(I[[Power_Control::period_s,now]]),now)
      and (forall u~Instant in birth(run) ., now are not ElapsedSince(run,realOf(I[[Power_Control::period_s,u]]),u)))
    implies
    ((I[[Power_Control::remaining_btty_time,now]] = I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- BLESS's axiom, assumed
  exact hA.1

/-! ### Power_Control.i::bbc1.9.1

Power_Control.i: <<P>> S1 <<Q1>> in sequential composition for bbc1.9

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Power_Control.i::bbc1.9
By: reduce succession
P [319] << AXIOM_RBT() >>
S [321] assign Remaining_Battery_Time.itm.value := remaining_btty_time
Q [322] << realOf(I[[Remaining_Battery_Time::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]) >>
```

Reduced in `PWC_2` (its obligations derived from `Power_Control.i::bbc1.9.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PWC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Power_Control.i::bbc1.9.2

Power_Control.i: <<Q1>> S2 <<Q>> in sequential composition for bbc1.9

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Power_Control.i::bbc1.9
By: reduce succession
P [322] << realOf(I[[Remaining_Battery_Time::itm::value,now]]) =
               realOf(I[[iPCA_Assertions::REMAINING_BATTERY_TIME,now]]) >>
S [324] send Remaining_Battery_Time.itm via Remaining_Battery_Time
Q [318] << true >>
```

Reduced in `PWC_2` (its obligations derived from `Power_Control.i::bbc1.9.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `PWC_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end PWC_1.Power_Control.i
