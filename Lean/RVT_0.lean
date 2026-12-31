import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# RVT_0:  verification conditions of ../iPCA_Operation_Threads.sysml, ../BLESS_Types.sysml, ../Physical_Types.sysml, ../Platform/Abstract_Devices.sysml, ../Platform/Buses.sysml, ../Platform/CPAL.sysml, ../Platform/Communications.sysml, ../Platform/Device_Drivers.sysml, ../Platform/Feature_Groups.sysml, ../Platform/Functional.sysml, ../Platform/Hardware.sysml, ../Platform/Human_Machine_Interface.sysml, ../Platform/Logging.sysml, ../Platform/Operation.sysml, ../Platform/Peripherals.sysml, ../Platform/Platform.sysml, ../Platform/Platform_Properties.sysml, ../Platform/Safety.sysml, ../Platform/Security.sysml, ../Platform/Separation.sysml, ../Platform/Services.sysml, ../Platform/Storage_Services.sysml, ../iPCA_Assertions.sysml, ../iPCA_Boss.sysml, ../iPCA_Buses.sysml, ../iPCA_Communication.sysml, ../iPCA_Context.sysml, ../iPCA_Control_Panel.sysml, ../iPCA_Drug_Library.sysml, ../iPCA_Feature_Groups.sysml, ../iPCA_HMI.sysml, ../iPCA_Hardware.sysml, ../iPCA_Hazard_Sets.sysml, ../iPCA_Medical_Device.sysml, ../iPCA_Operation.sysml, ../iPCA_Peripherals.sysml, ../iPCA_Power.sysml, ../iPCA_Properties.sysml, ../iPCA_Safety.sysml, ../iPCA_Security.sysml, ../iPCA_Services.sysml, ../iPCA_Types.sysml

Generated from `RVT_0.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace RVT_0.Reservoir_Volume_Tracker.i

/-- Reservoir_Volume_Tracker.i: Serban's Theorem:  disjunction of execute conditions leaving state look, <<M(look)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [2898] << true >>
S [2898] ->
Q [2925] << (not (I[[vial_loaded::itm::value,now]] = true))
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
P [2902] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1) >>
S [2901] ->
Q [2950] << (I[[vial_loaded::itm::value,now]] = true)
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
P [2904] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
S [2903] ->
Q [2968] << ((realOf(I[[upstream_flow_rate::itm::value,now]]) <= (1 / 36000000000))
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
P [2908] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1) >>
S [2907] ->
Q [3005] << (I[[vial_loaded::itm::value,now]] = true)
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
P [2910] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
S [2909] ->
Q [3023] << ((realOf(I[[upstream_flow_rate::itm::value,now]]) <= (1 / 36000000000))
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
P [2912] << true >>
S [2912] ->
Q [3046] << (I[[vial_loaded::itm::value,now]] = true)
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

/-! ### Reservoir_Volume_Tracker.i::load

Reservoir_Volume_Tracker.i: <<M(look) and x>> A <<M(compare)>> for load: look-[x]->compare{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2930] << I[[vial_loaded::itm::value,now]] = true >>
S [2934] first start;
         then assign myRx := prescription.itm.value {
           @Assert{k=AssertKind::post; f="<< I[[Reservoir_Volume_Tracker::myRx,now]] = "+
             "I[[prescription::itm::value,now]] >>";} }
         then assign num_samples := 0 {
           @Assert{k=AssertKind::post; f="<< I[[Reservoir_Volume_Tracker::num_samples,now]] = 0 >>";} }
         then assign volume := myRx.initial_volume - upstream_flow_rate.itm.value * iPCA_Properties::PCA_Period;
         then done;
Q [2904] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
```

Reduced in `RVT_1` (its obligations derived from `Reservoir_Volume_Tracker.i::load`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `RVT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Reservoir_Volume_Tracker.i: <<AGED(M(enough)) and x>> -> <<M(measure)>> for each_enough: enough-[x]->measure{}

`P implies Q` at every instant `now`.

```
P [2900] << (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
                realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
                (sumof s~Nat in 0 .. (valNat(I[[Reservoir_Volume_Tracker::num_samples,now]])) that
                (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-((s + 0) + 1))) *
                realOf(I[[iPCA_Properties::PCA_Period,now]]))
            and ElapsedSince(enough,realOf(I[[Reservoir_Volume_Tracker::period_s,now]]),now)
            and (forall u~Instant in birth(enough) ., now are
                   not ElapsedSince(enough,realOf(I[[Reservoir_Volume_Tracker::period_s,u]]),u)) >>
S [2945] ->
Q [2902] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1) >>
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

/-! ### Reservoir_Volume_Tracker.i::take

Reservoir_Volume_Tracker.i: <<M(measure) and x>> A <<M(compare)>> for take: measure-[x]->compare{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2902] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1)
            and (I[[vial_loaded::itm::value,now]] = true) >>
S [2954] first start;
         then assign volume := volume - upstream_flow_rate.itm.value * iPCA_Properties::PCA_Period {
           @Assert{k=AssertKind::post;
             f="<< LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) + 1, 0) >>";} }
         then assign num_samples := num_samples + 1;
         then done;
Q [2904] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
```

Reduced in `RVT_1` (its obligations derived from `Reservoir_Volume_Tracker.i::take`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `RVT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Reservoir_Volume_Tracker.i: <<M(compare) and x>> -> <<M(enough)>> for enough_left: compare-[x]->enough{}

`P implies Q` at every instant `now`.

```
P [2904] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0)
            and ((realOf(I[[upstream_flow_rate::itm::value,now]]) <= (1 / 36000000000))
                or (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.000001)) >>
S [2968] ->
Q [2900] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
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

/-! ### Reservoir_Volume_Tracker.i::is_low

Reservoir_Volume_Tracker.i: <<M(compare) and x>> A <<M(low)>> for is_low: compare-[x]->low{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2904] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0)
            and (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.0000005)) >>
S [2980] first start;
         then send new AadlEvent() via low_reservoir {
           @Assert{k=AssertKind::post; f="<< LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>";} }
         then done;
Q [2906] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
```

Reduced in `RVT_1` (its obligations derived from `Reservoir_Volume_Tracker.i::is_low`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `RVT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-! ### Reservoir_Volume_Tracker.i::is_empty

Reservoir_Volume_Tracker.i: <<M(compare) and x>> A <<M(empty_)>> for is_empty: compare-[x]->empty_{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2904] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0)
            and (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005)) >>
S [2993] first start;
         then send new AadlEvent() via empty_reservoir {
           @Assert{k=AssertKind::post; f="<< I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>";} }
         then done;
Q [2911] << true >>
```

Reduced in `RVT_1` (its obligations derived from `Reservoir_Volume_Tracker.i::is_empty`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `RVT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Reservoir_Volume_Tracker.i: <<AGED(M(low)) and x>> -> <<M(measure_low)>> for each_low: low-[x]->measure_low{}

`P implies Q` at every instant `now`.

```
P [2906] << (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
                realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
                (sumof s~Nat in 0 .. (valNat(I[[Reservoir_Volume_Tracker::num_samples,now]])) that
                (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-((s + 0) + 1))) *
                realOf(I[[iPCA_Properties::PCA_Period,now]]))
            and ElapsedSince(low,realOf(I[[Reservoir_Volume_Tracker::period_s,now]]),now)
            and (forall u~Instant in birth(low) ., now are
                   not ElapsedSince(low,realOf(I[[Reservoir_Volume_Tracker::period_s,u]]),u)) >>
S [3000] ->
Q [2908] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1) >>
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

/-! ### Reservoir_Volume_Tracker.i::take_low

Reservoir_Volume_Tracker.i: <<M(measure_low) and x>> A <<M(compare_low)>> for take_low: measure_low-[x]->compare_low{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2908] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1)
            and (I[[vial_loaded::itm::value,now]] = true) >>
S [3009] first start;
         then assign volume := volume - upstream_flow_rate.itm.value * iPCA_Properties::PCA_Period {
           @Assert{k=AssertKind::post;
             f="<< LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) + 1, 0) >>";} }
         then assign num_samples := num_samples + 1;
         then done;
Q [2910] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
```

Reduced in `RVT_1` (its obligations derived from `Reservoir_Volume_Tracker.i::take_low`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `RVT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

/-- Reservoir_Volume_Tracker.i: <<M(compare_low) and x>> -> <<M(low)>> for still_low: compare_low-[x]->low{}

`P implies Q` at every instant `now`.

```
P [2910] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0)
            and ((realOf(I[[upstream_flow_rate::itm::value,now]]) <= (1 / 36000000000))
                or (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.0000005)) >>
S [3023] ->
Q [2906] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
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

/-! ### Reservoir_Volume_Tracker.i::low_is_empty

Reservoir_Volume_Tracker.i: <<M(compare_low) and x>> A <<M(empty_)>> for low_is_empty: compare_low-[x]->empty_{A}

The Hoare triple `Triple(P, effect, Q)`, unfolded:  `P` at the effect's start implies `Q` when it is done.  It holds only with the semantics of the action (below):  reducing it by the action's rule (`Sequence`, `Send`, `Assignment`, ...) derives the next generation's obligations.

```
P [2910] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0)
            and ((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005)) >>
S [3034] first start;
         then send new AadlEvent() via empty_reservoir {
           @Assert{k=AssertKind::post; f="<< I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>";} }
         then done;
Q [2911] << true >>
```

Reduced in `RVT_1` (its obligations derived from `Reservoir_Volume_Tracker.i::low_is_empty`):  no theorem.  As a theorem
it would be false, `holds` closing over `effect`, any occurrence; it holds of the transition's
effect by its action's rules from `RVT_1`'s obligations, as a proof of the part puts together
(`reduce_succession`, `reduce_if_then_else`, `reduce_assignment`, ...). -/

end RVT_0.Reservoir_Volume_Tracker.i
