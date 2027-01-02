import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# RVT_1:  RVT_0.po with successions reduced

Generated from `RVT_1.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace RVT_1.Reservoir_Volume_Tracker.i

/-- Reservoir_Volume_Tracker.i: Serban's Theorem:  disjunction of execute conditions leaving state look, <<M(look)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [2916] << true >>
S [2916] ->
Q [2943] << (not (I[[vial_loaded::itm::value,now]] = true))
            or (I[[vial_loaded::itm::value,now]] = true) >>
``` -/
theorem look_serban : holds (cond% << look_serban :  :
    (((I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]))) and
      ((I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]])))
      and (0 <= I[[Reservoir_Volume_Tracker::num_samples,now]])
      and (realOf(I[[upstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^0)
      and (realOf(I[[iPCA_Properties::PCA_Period,now]]) = 0.005)
      and (realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]) = 0.000001)
      and (realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]) = 0.0000005))
    implies
    ((not (I[[vial_loaded::itm::value,now]] = true)) or (I[[vial_loaded::itm::value,now]] = true)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact (Classical.em _).symm

/-- Reservoir_Volume_Tracker.i: Serban's Theorem:  disjunction of execute conditions leaving state measure, <<M(measure)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [2920] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1) >>
S [2919] ->
Q [2968] << (I[[vial_loaded::itm::value,now]] = true)
            or (not (I[[vial_loaded::itm::value,now]] = true)) >>
``` -/
theorem measure_serban : holds (cond% << measure_serban :  :
    (((I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]))) and
      ((I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]])))
      and (0 <= I[[Reservoir_Volume_Tracker::num_samples,now]])
      and (realOf(I[[upstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^0)
      and (realOf(I[[iPCA_Properties::PCA_Period,now]]) = 0.005)
      and (realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]) = 0.000001)
      and (realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]) = 0.0000005))
    implies
    (((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 1))) *
      realOf(I[[iPCA_Properties::PCA_Period,now]])))
    implies
    ((I[[vial_loaded::itm::value,now]] = true) or (not (I[[vial_loaded::itm::value,now]] = true)))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact Classical.em _

/-- Reservoir_Volume_Tracker.i: Serban's Theorem:  disjunction of execute conditions leaving state compare, <<M(compare)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [2922] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
S [2921] ->
Q [2986] << ((realOf(I[[upstream_flow_rate::itm::value,now]]) <= (1 / 36000000000))
                or (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.000001))
            or (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.0000005))
            or (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005)) >>
``` -/
theorem compare_serban : holds (cond% << compare_serban :  :
    (((I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]))) and
      ((I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]])))
      and (0 <= I[[Reservoir_Volume_Tracker::num_samples,now]])
      and (realOf(I[[upstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^0)
      and (realOf(I[[iPCA_Properties::PCA_Period,now]]) = 0.005)
      and (realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]) = 0.000001)
      and (realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]) = 0.0000005))
    implies
    (((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) *
      realOf(I[[iPCA_Properties::PCA_Period,now]])))
    implies
    (((realOf(I[[upstream_flow_rate::itm::value,now]]) <= (1 / 36000000000))
      or (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.000001))
      or (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
      and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001))
      and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.0000005))
      or (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
      and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001))
      and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005)))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  rcases le_or_gt (realOf _) _ with h | h
  · exact Or.inl (Or.inl h)
  rcases le_or_gt _ (realOf _) with hv | hv
  · exact Or.inl (Or.inr hv)
  rcases le_or_gt _ (realOf _) with he | he
  · exact Or.inr (Or.inl ⟨⟨h, hv⟩, he⟩)
  · exact Or.inr (Or.inr ⟨⟨h, hv⟩, he⟩)

/-- Reservoir_Volume_Tracker.i: Serban's Theorem:  disjunction of execute conditions leaving state measure_low, <<M(measure_low)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [2926] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1) >>
S [2925] ->
Q [3023] << (I[[vial_loaded::itm::value,now]] = true)
            or (not (I[[vial_loaded::itm::value,now]] = true)) >>
``` -/
theorem measure_low_serban : holds (cond% << measure_low_serban :  :
    (((I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]))) and
      ((I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]])))
      and (0 <= I[[Reservoir_Volume_Tracker::num_samples,now]])
      and (realOf(I[[upstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^0)
      and (realOf(I[[iPCA_Properties::PCA_Period,now]]) = 0.005)
      and (realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]) = 0.000001)
      and (realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]) = 0.0000005))
    implies
    (((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 1))) *
      realOf(I[[iPCA_Properties::PCA_Period,now]])))
    implies
    ((I[[vial_loaded::itm::value,now]] = true) or (not (I[[vial_loaded::itm::value,now]] = true)))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact Classical.em _

/-- Reservoir_Volume_Tracker.i: Serban's Theorem:  disjunction of execute conditions leaving state compare_low, <<M(compare_low)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [2928] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
S [2927] ->
Q [3041] << ((realOf(I[[upstream_flow_rate::itm::value,now]]) <= (1 / 36000000000))
                or (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.0000005))
            or ((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005)) >>
``` -/
theorem compare_low_serban : holds (cond% << compare_low_serban :  :
    (((I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]))) and
      ((I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]])))
      and (0 <= I[[Reservoir_Volume_Tracker::num_samples,now]])
      and (realOf(I[[upstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^0)
      and (realOf(I[[iPCA_Properties::PCA_Period,now]]) = 0.005)
      and (realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]) = 0.000001)
      and (realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]) = 0.0000005))
    implies
    (((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) *
      realOf(I[[iPCA_Properties::PCA_Period,now]])))
    implies
    (((realOf(I[[upstream_flow_rate::itm::value,now]]) <= (1 / 36000000000))
      or (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.0000005))
      or ((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
      and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005)))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  rcases le_or_gt (realOf _) _ with h | h
  · exact Or.inl (Or.inl h)
  rcases le_or_gt _ (realOf _) with hv | hv
  · exact Or.inl (Or.inr hv)
  · exact Or.inr ⟨h, hv⟩

/-- Reservoir_Volume_Tracker.i: Serban's Theorem:  disjunction of execute conditions leaving state look_empty, <<M(look_empty)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [2930] << true >>
S [2930] ->
Q [3064] << (I[[vial_loaded::itm::value,now]] = true)
            or (not (I[[vial_loaded::itm::value,now]] = true)) >>
``` -/
theorem look_empty_serban : holds (cond% << look_empty_serban :  :
    (((I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]))) and
      ((I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]])))
      and (0 <= I[[Reservoir_Volume_Tracker::num_samples,now]])
      and (realOf(I[[upstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^0)
      and (realOf(I[[iPCA_Properties::PCA_Period,now]]) = 0.005)
      and (realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]) = 0.000001)
      and (realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]) = 0.0000005))
    implies
    ((I[[vial_loaded::itm::value,now]] = true) or (not (I[[vial_loaded::itm::value,now]] = true))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact Classical.em _

/-! ### Reservoir_Volume_Tracker.i::load.1

Reservoir_Volume_Tracker.i: <<P>> S1 <<Q1>> in sequential composition for load

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Reservoir_Volume_Tracker.i::load
By: reduce succession
P [2948] << I[[vial_loaded::itm::value,now]] = true >>
S [2953] assign myRx := prescription.itm.value
Q [2954] << I[[Reservoir_Volume_Tracker::myRx,now]] = I[[prescription::itm::value,now]] >>
```

Reduced in `RVT_2` (its obligations derived from `Reservoir_Volume_Tracker.i::load.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `RVT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Reservoir_Volume_Tracker.i::load.2

Reservoir_Volume_Tracker.i: <<Q1>> S2 <<Q2>> in sequential composition for load

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Reservoir_Volume_Tracker.i::load
By: reduce succession
P [2954] << I[[Reservoir_Volume_Tracker::myRx,now]] = I[[prescription::itm::value,now]] >>
S [2956] assign num_samples := 0
Q [2957] << I[[Reservoir_Volume_Tracker::num_samples,now]] = 0 >>
```

Reduced in `RVT_2` (its obligations derived from `Reservoir_Volume_Tracker.i::load.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `RVT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Reservoir_Volume_Tracker.i::load.3

Reservoir_Volume_Tracker.i: <<Q2>> S3 <<Q>> in sequential composition for load

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Reservoir_Volume_Tracker.i::load
By: reduce succession
P [2957] << I[[Reservoir_Volume_Tracker::num_samples,now]] = 0 >>
S [2958] assign volume := myRx.initial_volume - upstream_flow_rate.itm.value * props.PCA_Period
Q [2922] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
```

Reduced in `RVT_2` (its obligations derived from `Reservoir_Volume_Tracker.i::load.3`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `RVT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Reservoir_Volume_Tracker.i: <<AGED(M(enough)) and x>> -> <<M(measure)>> for each_enough: enough-[x]->measure{}

`P implies Q` at every instant `now`.

```
P [2918] << (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
                realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
                (sumof s~Nat in 0 .. (valNat(I[[Reservoir_Volume_Tracker::num_samples,now]])) that
                (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-((s + 0) + 1))) *
                realOf(I[[iPCA_Properties::PCA_Period,now]]))
            and ElapsedSince(enough,realOf(I[[Reservoir_Volume_Tracker::period_s,now]]),now)
            and (forall u~Instant in birth(enough) ., now are
                   not ElapsedSince(enough,realOf(I[[Reservoir_Volume_Tracker::period_s,u]]),u)) >>
S [2963] ->
Q [2920] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1) >>
``` -/
theorem each_enough : holds (cond% << each_enough : enough~Occurrence :
    (((I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]))) and
      ((I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]])))
      and (0 <= I[[Reservoir_Volume_Tracker::num_samples,now]])
      and (realOf(I[[upstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^0)
      and (realOf(I[[iPCA_Properties::PCA_Period,now]]) = 0.005)
      and (realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]) = 0.000001)
      and (realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]) = 0.0000005))
    implies
    (((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. (valNat(I[[Reservoir_Volume_Tracker::num_samples,now]])) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-((s + 0) + 1))) *
      realOf(I[[iPCA_Properties::PCA_Period,now]])) and
      ElapsedSince(enough,realOf(I[[Reservoir_Volume_Tracker::period_s,now]]),now)
      and (forall u~Instant in birth(enough) ., now are not
      ElapsedSince(enough,realOf(I[[Reservoir_Volume_Tracker::period_s,u]]),u)))
    implies
    ((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 1))) *
      realOf(I[[iPCA_Properties::PCA_Period,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- AGED:  each sample a period older
  exact hP.1

/-! ### Reservoir_Volume_Tracker.i::take.1

Reservoir_Volume_Tracker.i: <<P>> S1 <<Q1>> in sequential composition for take

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Reservoir_Volume_Tracker.i::take
By: reduce succession
P [2920] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1)
            and (I[[vial_loaded::itm::value,now]] = true) >>
S [2973] assign volume := volume - upstream_flow_rate.itm.value * props.PCA_Period
Q [2974] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) + 1, 0) >>
```

Reduced in `RVT_2` (its obligations derived from `Reservoir_Volume_Tracker.i::take.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `RVT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Reservoir_Volume_Tracker.i::take.2

Reservoir_Volume_Tracker.i: <<Q1>> S2 <<Q>> in sequential composition for take

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Reservoir_Volume_Tracker.i::take
By: reduce succession
P [2974] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) + 1, 0) >>
S [2976] assign num_samples := num_samples + 1
Q [2922] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
```

Reduced in `RVT_2` (its obligations derived from `Reservoir_Volume_Tracker.i::take.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `RVT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Reservoir_Volume_Tracker.i: <<M(compare) and x>> -> <<M(enough)>> for enough_left: compare-[x]->enough{}

`P implies Q` at every instant `now`.

```
P [2922] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0)
            and ((realOf(I[[upstream_flow_rate::itm::value,now]]) <= (1 / 36000000000))
                or (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.000001)) >>
S [2986] ->
Q [2918] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
``` -/
theorem enough_left : holds (cond% << enough_left :  :
    (((I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]))) and
      ((I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]])))
      and (0 <= I[[Reservoir_Volume_Tracker::num_samples,now]])
      and (realOf(I[[upstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^0)
      and (realOf(I[[iPCA_Properties::PCA_Period,now]]) = 0.005)
      and (realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]) = 0.000001)
      and (realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]) = 0.0000005))
    implies
    (((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) * realOf(I[[iPCA_Properties::PCA_Period,now]]))
      and ((realOf(I[[upstream_flow_rate::itm::value,now]]) <= (1 / 36000000000))
      or (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.000001)))
    implies
    ((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) *
      realOf(I[[iPCA_Properties::PCA_Period,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1

/-! ### Reservoir_Volume_Tracker.i::is_low.1

Reservoir_Volume_Tracker.i: <<P>> S1 <<Q1>> in sequential composition for is_low

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Reservoir_Volume_Tracker.i::is_low
By: reduce succession
P [2922] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0)
            and (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.0000005)) >>
S [2999] send new AadlEvent() via low_reservoir
Q [3000] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
```

Reduced in `RVT_2` (its obligations derived from `Reservoir_Volume_Tracker.i::is_low.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `RVT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Reservoir_Volume_Tracker.i::is_empty.1

Reservoir_Volume_Tracker.i: <<P>> S1 <<Q1>> in sequential composition for is_empty

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Reservoir_Volume_Tracker.i::is_empty
By: reduce succession
P [2922] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0)
            and (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005)) >>
S [3012] send new AadlEvent() via empty_reservoir
Q [3013] << I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>
```

Reduced in `RVT_2` (its obligations derived from `Reservoir_Volume_Tracker.i::is_empty.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `RVT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Reservoir_Volume_Tracker.i: <<AGED(M(low)) and x>> -> <<M(measure_low)>> for each_low: low-[x]->measure_low{}

`P implies Q` at every instant `now`.

```
P [2924] << (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
                realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
                (sumof s~Nat in 0 .. (valNat(I[[Reservoir_Volume_Tracker::num_samples,now]])) that
                (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-((s + 0) + 1))) *
                realOf(I[[iPCA_Properties::PCA_Period,now]]))
            and ElapsedSince(low,realOf(I[[Reservoir_Volume_Tracker::period_s,now]]),now)
            and (forall u~Instant in birth(low) ., now are
                   not ElapsedSince(low,realOf(I[[Reservoir_Volume_Tracker::period_s,u]]),u)) >>
S [3018] ->
Q [2926] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1) >>
``` -/
theorem each_low : holds (cond% << each_low : low~Occurrence :
    (((I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]))) and
      ((I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]])))
      and (0 <= I[[Reservoir_Volume_Tracker::num_samples,now]])
      and (realOf(I[[upstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^0)
      and (realOf(I[[iPCA_Properties::PCA_Period,now]]) = 0.005)
      and (realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]) = 0.000001)
      and (realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]) = 0.0000005))
    implies
    (((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. (valNat(I[[Reservoir_Volume_Tracker::num_samples,now]])) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-((s + 0) + 1))) *
      realOf(I[[iPCA_Properties::PCA_Period,now]])) and
      ElapsedSince(low,realOf(I[[Reservoir_Volume_Tracker::period_s,now]]),now)
      and (forall u~Instant in birth(low) ., now are not
      ElapsedSince(low,realOf(I[[Reservoir_Volume_Tracker::period_s,u]]),u)))
    implies
    ((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 1))) *
      realOf(I[[iPCA_Properties::PCA_Period,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  -- AGED:  each sample a period older
  exact hP.1

/-! ### Reservoir_Volume_Tracker.i::take_low.1

Reservoir_Volume_Tracker.i: <<P>> S1 <<Q1>> in sequential composition for take_low

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Reservoir_Volume_Tracker.i::take_low
By: reduce succession
P [2926] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1)
            and (I[[vial_loaded::itm::value,now]] = true) >>
S [3028] assign volume := volume - upstream_flow_rate.itm.value * props.PCA_Period
Q [3029] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) + 1, 0) >>
```

Reduced in `RVT_2` (its obligations derived from `Reservoir_Volume_Tracker.i::take_low.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `RVT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Reservoir_Volume_Tracker.i::take_low.2

Reservoir_Volume_Tracker.i: <<Q1>> S2 <<Q>> in sequential composition for take_low

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Reservoir_Volume_Tracker.i::take_low
By: reduce succession
P [3029] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) + 1, 0) >>
S [3031] assign num_samples := num_samples + 1
Q [2928] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
```

Reduced in `RVT_2` (its obligations derived from `Reservoir_Volume_Tracker.i::take_low.2`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `RVT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Reservoir_Volume_Tracker.i: <<M(compare_low) and x>> -> <<M(low)>> for still_low: compare_low-[x]->low{}

`P implies Q` at every instant `now`.

```
P [2928] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0)
            and ((realOf(I[[upstream_flow_rate::itm::value,now]]) <= (1 / 36000000000))
                or (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.0000005)) >>
S [3041] ->
Q [2924] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
``` -/
theorem still_low : holds (cond% << still_low :  :
    (((I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]))) and
      ((I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true) iff (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) <
      realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]])))
      and (0 <= I[[Reservoir_Volume_Tracker::num_samples,now]])
      and (realOf(I[[upstream_flow_rate::itm::value,now]]) = (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^0)
      and (realOf(I[[iPCA_Properties::PCA_Period,now]]) = 0.005)
      and (realOf(I[[iPCA_Properties::Low_Reservoir_Volume,now]]) = 0.000001)
      and (realOf(I[[iPCA_Properties::Empty_Reservoir_Volume,now]]) = 0.0000005))
    implies
    (((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) * realOf(I[[iPCA_Properties::PCA_Period,now]]))
      and ((realOf(I[[upstream_flow_rate::itm::value,now]]) <= (1 / 36000000000))
      or (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.0000005)))
    implies
    ((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) *
      realOf(I[[iPCA_Properties::PCA_Period,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1

/-! ### Reservoir_Volume_Tracker.i::low_is_empty.1

Reservoir_Volume_Tracker.i: <<P>> S1 <<Q1>> in sequential composition for low_is_empty

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
From: Reservoir_Volume_Tracker.i::low_is_empty
By: reduce succession
P [2928] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0)
            and ((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005)) >>
S [3053] send new AadlEvent() via empty_reservoir
Q [3054] << I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>
```

Reduced in `RVT_2` (its obligations derived from `Reservoir_Volume_Tracker.i::low_is_empty.1`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `RVT_2`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end RVT_1.Reservoir_Volume_Tracker.i
