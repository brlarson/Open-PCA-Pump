import PO
open SFS PO
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`):  every theorem
-- takes them, and holds in every model of their laws.
variable [PortEventFn] [ArrivalFn]
set_option linter.unusedSectionVars false

/-!
# RVT_2:  RVT_1.po with atomic actions reduced

Generated from `RVT_2.po` by `PO.lean` (Lean4SFS):  regenerate it, rather than edit the
statements, when the `.po` changes.  Each theorem is one obligation; prove it in place of its
`sorry`.  Regenerating keeps each proof whose theorem's statement is unchanged, and an obligation
carried over unchanged from the previous generation gets its proof there; a proof whose statement
changed is kept in a comment after `sorry`.  Anything else added here is not kept.
-/

namespace RVT_2.Reservoir_Volume_Tracker.i

/-- Reservoir_Volume_Tracker.i: Serban's Theorem:  disjunction of execute conditions leaving state look, <<M(look)>> -> <<e1 or e2 or . . . en>>

`P implies Q` at every instant `now`.

```
P [2861] << true >>
S [2861] ->
Q [2888] << (not (I[[vial_loaded::itm::value,now]] = true))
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
P [2865] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1) >>
S [2864] ->
Q [2913] << (I[[vial_loaded::itm::value,now]] = true)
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
P [2867] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
S [2866] ->
Q [2931] << ((realOf(I[[upstream_flow_rate::itm::value,now]]) <= (1 / 36000000000))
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
P [2871] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1) >>
S [2870] ->
Q [2968] << (I[[vial_loaded::itm::value,now]] = true)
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
P [2873] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
S [2872] ->
Q [2986] << ((realOf(I[[upstream_flow_rate::itm::value,now]]) <= (1 / 36000000000))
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
P [2875] << true >>
S [2875] ->
Q [3009] << (I[[vial_loaded::itm::value,now]] = true)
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

/-- Reservoir_Volume_Tracker.i: <<P>> -> <<Q[myRx := prescription.itm.value]>> for assignment (Assignment, wp) in load.1

`P implies Q` at every instant `now`.

```
From: Reservoir_Volume_Tracker.i::load.1
By: Assignment
P [2893] << I[[vial_loaded::itm::value,now]] = true >>
S [2898] ->
Q [2899] << I[[prescription::itm::value,now]] = I[[prescription::itm::value,now]] >>
``` -/
theorem «load.1.1» : holds (cond% << load_1_1 :  :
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
    ((I[[vial_loaded::itm::value,now]] = true)
    implies
    (I[[prescription::itm::value,now]] = I[[prescription::itm::value,now]])) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  rfl

/-- Reservoir_Volume_Tracker.i: <<P>> -> <<Q[num_samples := 0]>> for assignment (Assignment, wp) in load.2

`P implies Q` at every instant `now`.

```
From: Reservoir_Volume_Tracker.i::load.2
By: Assignment
P [2899] << I[[Reservoir_Volume_Tracker::myRx,now]] = I[[prescription::itm::value,now]] >>
S [2901] ->
Q [2902] << 0 = 0 >>
``` -/
theorem «load.2.1» : holds (cond% << load_2_1 :  :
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
    ((I[[Reservoir_Volume_Tracker::myRx,now]] = I[[prescription::itm::value,now]])
    implies
    (0 = 0)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  rfl

/-- Reservoir_Volume_Tracker.i: <<P>> -> <<Q[volume := myRx.initial_volume - upstream_flow_rate.itm.value * iPCA_Properties::PCA_Period]>> for assignment (Assignment, wp) in load.3

`P implies Q` at every instant `now`.

```
From: Reservoir_Volume_Tracker.i::load.3
By: Assignment
P [2902] << I[[Reservoir_Volume_Tracker::num_samples,now]] = 0 >>
S [2903] ->
Q [2867] << ((realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
                (realOf(I[[upstream_flow_rate::itm::value,now]]) * 0.005)) =
                realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
                (sumof s~Nat in 0 .. valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) that
                (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) *
                realOf(I[[iPCA_Properties::PCA_Period,now]])) >>
``` -/
theorem «load.3.1» : holds (cond% << load_3_1 :  :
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
    ((I[[Reservoir_Volume_Tracker::num_samples,now]] = 0)
    implies
    (((realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (realOf(I[[upstream_flow_rate::itm::value,now]]) * 0.005)) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) *
      realOf(I[[iPCA_Properties::PCA_Period,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨hLow, hEmpty, ⟨m, k, hm, hk, h0k⟩, hFlow, hPer, hL, hE⟩ := hA
  have hsum : ∀ (n : ℕ) (f : ℕ → ℝ),
      (∑' a, {a | a ∈ Set.Icc 0 n}.indicator f a) = ∑ a ∈ Finset.range (n + 1), f a := by
    intro n f
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun a ha => Set.indicator_of_mem ?_ _
      exact ⟨Nat.zero_le _, Nat.le_of_lt_succ (Finset.mem_range.mp ha)⟩
    · exact fun b hb => Set.indicator_of_notMem
        (fun h => hb (Finset.mem_range.mpr (Nat.lt_succ_of_le h.2))) _
  have hn := (congrArg valNat hP).trans (valNat_ofInt 0)
  -- the first sample alone
  have h1 : ∀ (N : ℕ) (R : ℕ → ℝ), N = 0 →
      R 0 = ∑' s, {s | s ∈ Set.Icc 0 N}.indicator (fun s => R (s + 0)) s := by
    intro N R h
    rw [h, hsum]
    exact (Finset.sum_range_one _).symm
  refine Eq.trans ?_ (congrArg (_ - · * _)
    (h1 _ (fun k => (fun t => realOf (Get _ _ t)) (ago _ _ k)) hn))
  exact congrArg (_ - ·) (congrArg₂ (· * ·) hFlow hPer.symm)

/-- Reservoir_Volume_Tracker.i: <<AGED(M(enough)) and x>> -> <<M(measure)>> for each_enough: enough-[x]->measure{}

`P implies Q` at every instant `now`.

```
P [2863] << (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
                realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
                (sumof s~Nat in 0 .. (valNat(I[[Reservoir_Volume_Tracker::num_samples,now]])) that
                (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-((s + 0) + 1))) *
                realOf(I[[iPCA_Properties::PCA_Period,now]]))
            and ElapsedSince(enough,realOf(I[[Reservoir_Volume_Tracker::period_s,now]]),now)
            and (forall u~Instant in birth(enough) ., now are
                   not ElapsedSince(enough,realOf(I[[Reservoir_Volume_Tracker::period_s,u]]),u)) >>
S [2908] ->
Q [2865] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1) >>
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

/-- Reservoir_Volume_Tracker.i: <<P>> -> <<Q[volume := volume - upstream_flow_rate.itm.value * iPCA_Properties::PCA_Period]>> for assignment (Assignment, wp) in take.1

`P implies Q` at every instant `now`.

```
From: Reservoir_Volume_Tracker.i::take.1
By: Assignment
P [2865] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1)
            and (I[[vial_loaded::itm::value,now]] = true) >>
S [2918] ->
Q [2919] << ((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) -
                (realOf(I[[upstream_flow_rate::itm::value,now]]) * 0.005)) =
                realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
                (sumof s~Nat in 0 .. (valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) + 1)
                that (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) *
                realOf(I[[iPCA_Properties::PCA_Period,now]])) >>
``` -/
theorem «take.1.1» : holds (cond% << take_1_1 :  :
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
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 1))) * realOf(I[[iPCA_Properties::PCA_Period,now]]))
      and (I[[vial_loaded::itm::value,now]] = true))
    implies
    (((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) - (realOf(I[[upstream_flow_rate::itm::value,now]]) * 0.005)) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. (valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) + 1) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) *
      realOf(I[[iPCA_Properties::PCA_Period,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨hLow, hEmpty, ⟨m, k, hm, hk, h0k⟩, hFlow, hPer, hL, hE⟩ := hA
  obtain ⟨hV, -⟩ := hP
  have hsum : ∀ (n : ℕ) (f : ℕ → ℝ),
      (∑' a, {a | a ∈ Set.Icc 0 n}.indicator f a) = ∑ a ∈ Finset.range (n + 1), f a := by
    intro n f
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun a ha => Set.indicator_of_mem ?_ _
      exact ⟨Nat.zero_le _, Nat.le_of_lt_succ (Finset.mem_range.mp ha)⟩
    · exact fun b hb => Set.indicator_of_notMem
        (fun h => hb (Finset.mem_range.mpr (Nat.lt_succ_of_le h.2))) _
  -- one more period:  the earlier samples a period older, and this one's flow
  have hnext : ∀ (N : ℕ) (R : ℕ → ℝ),
      (∑' s, {s | s ∈ Set.Icc 0 N}.indicator (fun s => R (s + 1)) s) + R 0 =
        ∑' s, {s | s ∈ Set.Icc 0 (N + 1)}.indicator (fun s => R (s + 0)) s := by
    intro N R
    rw [hsum, hsum]
    exact (Finset.sum_range_succ' R (N + 1)).symm
  refine Eq.trans ?_ (congrArg (_ - · * _)
    (hnext _ (fun k => (fun t => realOf (Get _ _ t)) (ago _ _ k))))
  refine (congrArg₂ (· - ·) hV (congrArg₂ (· * ·) hFlow hPer.symm)).trans ?_
  show _ - _ * _ - _ * _ = _ - (_ + _) * _
  ring

/-- Reservoir_Volume_Tracker.i: <<P>> -> <<Q[num_samples := num_samples + 1]>> for assignment (Assignment, wp) in take.2

`P implies Q` at every instant `now`.

```
From: Reservoir_Volume_Tracker.i::take.2
By: Assignment
P [2919] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) + 1, 0) >>
S [2921] ->
Q [2867] << (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
                realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
                (sumof s~Nat in 0 .. valNat((I[[Reservoir_Volume_Tracker::num_samples,now]] + 1))
                that (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) *
                realOf(I[[iPCA_Properties::PCA_Period,now]])) >>
``` -/
theorem «take.2.1» : holds (cond% << take_2_1 :  :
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
      (sumof s~Nat in 0 .. (valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) + 1) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) *
      realOf(I[[iPCA_Properties::PCA_Period,now]])))
    implies
    ((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. valNat((I[[Reservoir_Volume_Tracker::num_samples,now]] + 1)) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) *
      realOf(I[[iPCA_Properties::PCA_Period,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨hLow, hEmpty, ⟨m, k, hm, hk, h0k⟩, hFlow, hPer, hL, hE⟩ := hA
  unfold IsInt at hm hk
  have hk' := (congrArg valNat hk).trans (valNat_ofInt k)
  have hm0 : (0 : ℤ) = m := ofInt_injective hm
  have hk1 : valNat (_ + 1) = valNat _ + 1 := (congrArg (fun a => valNat (a + 1)) hk).trans
    (((congrArg valNat (ofInt_add k 1)).trans (valNat_ofInt _)).trans
      ((show (k + 1).toNat = k.toNat + 1 by omega).trans (congrArg (· + 1) hk'.symm)))
  exact hP.trans (congrArg (fun n => _ - (∑' s, {s | s ∈ Set.Icc 0 n}.indicator _ s) * _) hk1.symm)

/-- Reservoir_Volume_Tracker.i: <<M(compare) and x>> -> <<M(enough)>> for enough_left: compare-[x]->enough{}

`P implies Q` at every instant `now`.

```
P [2867] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0)
            and ((realOf(I[[upstream_flow_rate::itm::value,now]]) <= (1 / 36000000000))
                or (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.000001)) >>
S [2931] ->
Q [2863] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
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

/-- Reservoir_Volume_Tracker.i: <<P>> -> <<M(low_reservoir)>> for output on event port low_reservoir (SendEventPort) in is_low.1

`P implies Q` at every instant `now`.

```
From: Reservoir_Volume_Tracker.i::is_low.1
By: SendEventPort
P [2867] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0)
            and (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.0000005)) >>
S [2944] ->
Q [2795] << I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true >>
``` -/
theorem «is_low.1.1» : holds (cond% << is_low_1_1 :  :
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
      and (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
      and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001))
      and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.0000005)))
    implies
    (I[[iPCA_Assertions::LOW_RESERVOIR,now]] = true)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨hLow, hEmpty, ⟨m, k, hm, hk, h0k⟩, hFlow, hPer, hL, hE⟩ := hA
  exact hLow.mpr (lt_of_lt_of_eq hP.2.1.2 hL.symm)

/-- Reservoir_Volume_Tracker.i: <<P and low_reservoir@now and Occurs(low_reservoir,now)>> -> <<Q>> for output on event port low_reservoir (SendEventPort) in is_low.1

`P implies Q` at every instant `now`.

```
From: Reservoir_Volume_Tracker.i::is_low.1
By: SendEventPort
P [2867] << (LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0)
                and (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.0000005)))
            and low_reservoir@now
            and Occurs(low_reservoir,now) >>
S [2944] ->
Q [2945] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
``` -/
theorem «is_low.1.2» : holds (cond% << is_low_1_2 : low_reservoir~Occurrence :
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
    ((((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) * realOf(I[[iPCA_Properties::PCA_Period,now]]))
      and (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
      and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001))
      and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.0000005))) and low_reservoir@now
      and Occurs(low_reservoir,now))
    implies
    ((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) *
      realOf(I[[iPCA_Properties::PCA_Period,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  exact hP.1.1

/-- Reservoir_Volume_Tracker.i: <<P>> -> <<M(empty_reservoir)>> for output on event port empty_reservoir (SendEventPort) in is_empty.1

`P implies Q` at every instant `now`.

```
From: Reservoir_Volume_Tracker.i::is_empty.1
By: SendEventPort
P [2867] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0)
            and (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005)) >>
S [2957] ->
Q [2799] << I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>
``` -/
theorem «is_empty.1.1» : holds (cond% << is_empty_1_1 :  :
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
      and (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
      and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001))
      and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005)))
    implies
    (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨hLow, hEmpty, ⟨m, k, hm, hk, h0k⟩, hFlow, hPer, hL, hE⟩ := hA
  exact hEmpty.mpr (lt_of_lt_of_eq hP.2.2 hE.symm)

/-- Reservoir_Volume_Tracker.i: <<P and empty_reservoir@now and Occurs(empty_reservoir,now)>> -> <<Q>> for output on event port empty_reservoir (SendEventPort) in is_empty.1

`P implies Q` at every instant `now`.

```
From: Reservoir_Volume_Tracker.i::is_empty.1
By: SendEventPort
P [2867] << (LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0)
                and (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005)))
            and empty_reservoir@now
            and Occurs(empty_reservoir,now) >>
S [2957] ->
Q [2958] << I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>
``` -/
theorem «is_empty.1.2» : holds (cond% << is_empty_1_2 : empty_reservoir~Occurrence :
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
    ((((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) * realOf(I[[iPCA_Properties::PCA_Period,now]]))
      and (((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
      and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.000001))
      and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005))) and empty_reservoir@now
      and Occurs(empty_reservoir,now))
    implies
    (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨hLow, hEmpty, ⟨m, k, hm, hk, h0k⟩, hFlow, hPer, hL, hE⟩ := hA
  exact hEmpty.mpr (lt_of_lt_of_eq hP.1.2.2 hE.symm)

/-- Reservoir_Volume_Tracker.i: <<AGED(M(low)) and x>> -> <<M(measure_low)>> for each_low: low-[x]->measure_low{}

`P implies Q` at every instant `now`.

```
P [2869] << (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
                realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
                (sumof s~Nat in 0 .. (valNat(I[[Reservoir_Volume_Tracker::num_samples,now]])) that
                (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-((s + 0) + 1))) *
                realOf(I[[iPCA_Properties::PCA_Period,now]]))
            and ElapsedSince(low,realOf(I[[Reservoir_Volume_Tracker::period_s,now]]),now)
            and (forall u~Instant in birth(low) ., now are
                   not ElapsedSince(low,realOf(I[[Reservoir_Volume_Tracker::period_s,u]]),u)) >>
S [2963] ->
Q [2871] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1) >>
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

/-- Reservoir_Volume_Tracker.i: <<P>> -> <<Q[volume := volume - upstream_flow_rate.itm.value * iPCA_Properties::PCA_Period]>> for assignment (Assignment, wp) in take_low.1

`P implies Q` at every instant `now`.

```
From: Reservoir_Volume_Tracker.i::take_low.1
By: Assignment
P [2871] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 1)
            and (I[[vial_loaded::itm::value,now]] = true) >>
S [2973] ->
Q [2974] << ((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) -
                (realOf(I[[upstream_flow_rate::itm::value,now]]) * 0.005)) =
                realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
                (sumof s~Nat in 0 .. (valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) + 1)
                that (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) *
                realOf(I[[iPCA_Properties::PCA_Period,now]])) >>
``` -/
theorem «take_low.1.1» : holds (cond% << take_low_1_1 :  :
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
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 1))) * realOf(I[[iPCA_Properties::PCA_Period,now]]))
      and (I[[vial_loaded::itm::value,now]] = true))
    implies
    (((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) - (realOf(I[[upstream_flow_rate::itm::value,now]]) * 0.005)) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. (valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) + 1) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) *
      realOf(I[[iPCA_Properties::PCA_Period,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨hLow, hEmpty, ⟨m, k, hm, hk, h0k⟩, hFlow, hPer, hL, hE⟩ := hA
  obtain ⟨hV, -⟩ := hP
  have hsum : ∀ (n : ℕ) (f : ℕ → ℝ),
      (∑' a, {a | a ∈ Set.Icc 0 n}.indicator f a) = ∑ a ∈ Finset.range (n + 1), f a := by
    intro n f
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun a ha => Set.indicator_of_mem ?_ _
      exact ⟨Nat.zero_le _, Nat.le_of_lt_succ (Finset.mem_range.mp ha)⟩
    · exact fun b hb => Set.indicator_of_notMem
        (fun h => hb (Finset.mem_range.mpr (Nat.lt_succ_of_le h.2))) _
  -- one more period:  the earlier samples a period older, and this one's flow
  have hnext : ∀ (N : ℕ) (R : ℕ → ℝ),
      (∑' s, {s | s ∈ Set.Icc 0 N}.indicator (fun s => R (s + 1)) s) + R 0 =
        ∑' s, {s | s ∈ Set.Icc 0 (N + 1)}.indicator (fun s => R (s + 0)) s := by
    intro N R
    rw [hsum, hsum]
    exact (Finset.sum_range_succ' R (N + 1)).symm
  refine Eq.trans ?_ (congrArg (_ - · * _)
    (hnext _ (fun k => (fun t => realOf (Get _ _ t)) (ago _ _ k))))
  refine (congrArg₂ (· - ·) hV (congrArg₂ (· * ·) hFlow hPer.symm)).trans ?_
  show _ - _ * _ - _ * _ = _ - (_ + _) * _
  ring

/-- Reservoir_Volume_Tracker.i: <<P>> -> <<Q[num_samples := num_samples + 1]>> for assignment (Assignment, wp) in take_low.2

`P implies Q` at every instant `now`.

```
From: Reservoir_Volume_Tracker.i::take_low.2
By: Assignment
P [2974] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) + 1, 0) >>
S [2976] ->
Q [2873] << (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
                realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
                (sumof s~Nat in 0 .. valNat((I[[Reservoir_Volume_Tracker::num_samples,now]] + 1))
                that (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) *
                realOf(I[[iPCA_Properties::PCA_Period,now]])) >>
``` -/
theorem «take_low.2.1» : holds (cond% << take_low_2_1 :  :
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
      (sumof s~Nat in 0 .. (valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) + 1) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) *
      realOf(I[[iPCA_Properties::PCA_Period,now]])))
    implies
    ((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. valNat((I[[Reservoir_Volume_Tracker::num_samples,now]] + 1)) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) *
      realOf(I[[iPCA_Properties::PCA_Period,now]])))) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨hLow, hEmpty, ⟨m, k, hm, hk, h0k⟩, hFlow, hPer, hL, hE⟩ := hA
  unfold IsInt at hm hk
  have hk' := (congrArg valNat hk).trans (valNat_ofInt k)
  have hm0 : (0 : ℤ) = m := ofInt_injective hm
  have hk1 : valNat (_ + 1) = valNat _ + 1 := (congrArg (fun a => valNat (a + 1)) hk).trans
    (((congrArg valNat (ofInt_add k 1)).trans (valNat_ofInt _)).trans
      ((show (k + 1).toNat = k.toNat + 1 by omega).trans (congrArg (· + 1) hk'.symm)))
  exact hP.trans (congrArg (fun n => _ - (∑' s, {s | s ∈ Set.Icc 0 n}.indicator _ s) * _) hk1.symm)

/-- Reservoir_Volume_Tracker.i: <<M(compare_low) and x>> -> <<M(low)>> for still_low: compare_low-[x]->low{}

`P implies Q` at every instant `now`.

```
P [2873] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0)
            and ((realOf(I[[upstream_flow_rate::itm::value,now]]) <= (1 / 36000000000))
                or (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) >= 0.0000005)) >>
S [2986] ->
Q [2869] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0) >>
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

/-- Reservoir_Volume_Tracker.i: <<P>> -> <<M(empty_reservoir)>> for output on event port empty_reservoir (SendEventPort) in low_is_empty.1

`P implies Q` at every instant `now`.

```
From: Reservoir_Volume_Tracker.i::low_is_empty.1
By: SendEventPort
P [2873] << LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0)
            and ((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005)) >>
S [2998] ->
Q [2799] << I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>
``` -/
theorem «low_is_empty.1.1» : holds (cond% << low_is_empty_1_1 :  :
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
      and ((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
      and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005)))
    implies
    (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨hLow, hEmpty, ⟨m, k, hm, hk, h0k⟩, hFlow, hPer, hL, hE⟩ := hA
  exact hEmpty.mpr (lt_of_lt_of_eq hP.2.2 hE.symm)

/-- Reservoir_Volume_Tracker.i: <<P and empty_reservoir@now and Occurs(empty_reservoir,now)>> -> <<Q>> for output on event port empty_reservoir (SendEventPort) in low_is_empty.1

`P implies Q` at every instant `now`.

```
From: Reservoir_Volume_Tracker.i::low_is_empty.1
By: SendEventPort
P [2873] << (LEFT(valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]), 0)
                and ((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
                and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005)))
            and empty_reservoir@now
            and Occurs(empty_reservoir,now) >>
S [2998] ->
Q [2999] << I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true >>
``` -/
theorem «low_is_empty.1.2» : holds (cond% << low_is_empty_1_2 : empty_reservoir~Occurrence :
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
    ((((realOf(I[[Reservoir_Volume_Tracker::volume,now]]) =
      realOf(I[[Reservoir_Volume_Tracker::myRx::initial_volume,now]]) -
      (sumof s~Nat in 0 .. valNat(I[[Reservoir_Volume_Tracker::num_samples,now]]) that
      (realOf(I[[iPCA_Assertions::UPSTREAM_FLOW_RATE,now]]))^(-(s + 0))) * realOf(I[[iPCA_Properties::PCA_Period,now]]))
      and ((realOf(I[[upstream_flow_rate::itm::value,now]]) > (1 / 36000000000))
      and (realOf(I[[Reservoir_Volume_Tracker::volume,now]]) < 0.0000005))) and empty_reservoir@now
      and Occurs(empty_reservoir,now))
    implies
    (I[[iPCA_Assertions::EMPTY_RESERVOIR,now]] = true)) >>) := by
  simp only [holds, id]; intros; rename_i hA hP
  obtain ⟨hLow, hEmpty, ⟨m, k, hm, hk, h0k⟩, hFlow, hPer, hL, hE⟩ := hA
  exact hEmpty.mpr (lt_of_lt_of_eq hP.1.2.2 hE.symm)

end RVT_2.Reservoir_Volume_Tracker.i
